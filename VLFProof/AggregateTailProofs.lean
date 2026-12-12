module

public import VLFProof.EarlyTailProofs
public import VLFProof.GaussianSumProofs
public import VLFProof.UniformConverseProofs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Classical Topology
namespace VLF.Early

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem eventProb_le_one {A : Type} [Fintype A] {p : A → ℝ}
    (hp : IsPMF p) (E : A → Prop) : eventProb p E ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hp.nonneg i)

private theorem eventProb_mono {A : Type} [Fintype A] {p : A → ℝ}
    (hp : IsPMF p) {E F : A → Prop} (h : ∀ a, E a → F a) :
    eventProb p E ≤ eventProb p F := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hp.nonneg i)
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
  exact h a ha

private theorem eventProb_eq_zero_of_null {A : Type} [Fintype A] {p : A → ℝ}
    (E : A → Prop) (h : ∀ a, E a → p a = 0) : eventProb p E = 0 :=
  Finset.sum_eq_zero fun a ha => h a (Finset.mem_filter.mp ha).2

private theorem tail_zero_time (W : X → Y → ℝ) (p : X → ℝ) {M : ℕ} (d : Code X Y M)
    {ξ : ℝ} (hξ : ξ < log M) : tail W p d 0 ξ = 0 := by
  apply eventProb_eq_zero_of_null
  intro a h
  simp [infoSum] at h
  linarith only [h,hξ]

private theorem tail_at_reverse_index {W : X → Y → ℝ} (hw : dmc W) (hc : 0 < capacity W)
    {p : X → ℝ} (hp : optimal W p) {M : ℕ} (d : Code X Y M) (hd : regular W d)
    (hM : 1 ≤ M) (hL : 0 < log M) (hξ : 0 < slack M) (hξ' : slack M < log M)
    {n j : ℕ} (hIndex : n+1+j = cutoff W M) (hJ : 2*slack M/capacity W ≤ j)
    {B : ℝ} (hB : 0 < B) (hB' : bCh W p ≤ B) :
    tail W p d n (slack M) ≤
      exp (-(capacity W^3/(2*B^2) * (j:ℝ)^2)/log M) := by
  by_cases hn : n = 0
  · subst n
    rw [tail_zero_time W p d hξ']
    exact (exp_pos _).le
  have hn' := Nat.pos_of_ne_zero hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hJpos : (0:ℝ) < j := (div_pos (by positivity) hc).trans_le hJ
  have hG := thresholdGap_proof W hw hc
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hG
  have hcut : (cutoff W M : ℝ) ≤ log M/capacity W :=
    Nat.floor_le (div_nonneg hL.le hc.le)
  have hIndex' : (n:ℝ)+1+(j:ℝ) = cutoff W M := by exact_mod_cast hIndex
  rw [← hIndex'] at hcut
  have hcut' := (le_div_iff₀ hc).mp hcut
  have hgap : capacity W*(j:ℝ)/2 ≤ log M-slack M-(n:ℝ)*capacity W := by
    have hj := (div_le_iff₀ hc).mp hJ
    nlinarith only [hcut',hj,hc]
  let P := physicalAt W d n
  have hP : IsPMF P := fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw.2.2 n
  have hNonneg : 0 ≤ bCh W p := by
    obtain ⟨x⟩ := hw.1
    obtain ⟨l,u,hlu,hwidth,_⟩ := row_density_interval hw.2.2 p x
    exact (sub_nonneg.mpr hlu).trans hwidth
  obtain ⟨htail,hzero⟩ := (fixedTimeTail_proof W) hw hc p hp M d hd n
  rcases hNonneg.eq_or_lt with hz | hb
  · have ht : tail W p d n (slack M) = 0 := by
      apply eventProb_eq_zero_of_null
      intro z h
      by_contra hp'
      have hp0 : 0 < P z := lt_of_le_of_ne (hP.nonneg z) (Ne.symm hp')
      have h₁ := hzero hz.symm z hp0
      change log M-slack M ≤ infoSum W p d z at h
      nlinarith only [h₁,h,hgap,mul_pos hc hJpos]
    rw [ht]
    exact (exp_pos _).le
  · have hmono : tail W p d n (slack M) ≤ eventProb P
        (fun z => capacity W*(j:ℝ)/2 ≤ infoSum W p d z-(n:ℝ)*capacity W) :=
      eventProb_mono hP (fun z h => by
        change log M-slack M ≤ infoSum W p d z at h
        linarith only [hgap,h])
    refine (hmono.trans (htail hb hn' _ (by positivity))).trans (exp_le_exp.mpr ?_)
    have hnL : (n:ℝ)*capacity W ≤ log M := by
      nlinarith only [hcut',hc,mul_nonneg hJpos.le hc.le]
    have hB2 : bCh W p ^ 2 ≤ B^2 := pow_le_pow_left₀ hb.le hB' 2
    have hh : (n:ℝ)*bCh W p^2*capacity W ≤ bCh W p^2*log M := by
      nlinarith only [mul_le_mul_of_nonneg_left hnL (sq_nonneg (bCh W p))]
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hB2 hL.le)
    have hpos : 0 < (n:ℝ)*bCh W p^2 := mul_pos hnR (sq_pos_of_pos hb)
    simp only [neg_div]
    apply neg_le_neg
    apply (div_le_div_iff₀ hL hpos).mpr
    have hmult := mul_le_mul_of_nonneg_left hh' (show 0 ≤ capacity W^2*(j:ℝ)^2/(2*B^2) by positivity)
    have h₁ : (capacity W^3/(2*B^2)*(j:ℝ)^2)*((n:ℝ)*bCh W p^2) =
        (capacity W^2*(j:ℝ)^2/(2*B^2))*((n:ℝ)*bCh W p^2*capacity W) := by ring
    have h₂ : 2*(capacity W*(j:ℝ)/2)^2*log M =
        (capacity W^2*(j:ℝ)^2/(2*B^2))*(B^2*log M) := by field_simp <;> ring
    rwa [h₁,h₂]

theorem aggregate_of_gaussian (W : X → Y → ℝ) (hG : gaussianSum) : aggregate W := by
  intro hw hc p hp
  let B := max 1 (bCh W p)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let c := capacity W ^ 3 / (2*B^2)
  have hc' : 0 < c := by unfold c; positivity
  obtain ⟨K,hK,hGauss⟩ := hG c hc'
  let D := 2/capacity W+1+K+1/capacity W
  refine ⟨D,by unfold D; positivity,?_⟩
  have hLog := log_nat_tendsto_atTop
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ)/2)).bound
    (show 0 < (1:ℝ)/2 by norm_num)
  have hsmall' := hLog.eventually hsmall
  have hsmallL := hLog.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < (1:ℝ)/4 by norm_num))
  filter_upwards [hGauss,hsmall',hsmallL,hLog.eventually_gt_atTop 1,
    eventually_ge_atTop (1:ℕ)] with M hGs hsl hsl' hM hM1
  let L := log (M:ℝ)
  let ξ := slack M
  have hL : 0 < L := zero_lt_one.trans hM
  have hLogL := log_pos hM
  have hξ : 0 < ξ := by unfold ξ slack; positivity
  have hrs : 1 ≤ sqrt L := by simpa using sqrt_le_sqrt hM.le
  have hsqrt : ξ ≤ sqrt L := by
    change ‖log L‖ ≤ ((1:ℝ)/2)*‖L^((1:ℝ)/2)‖ at hsl
    simp only [Real.norm_eq_abs,abs_of_nonneg hLogL.le,
      abs_of_nonneg (rpow_nonneg hL.le _)] at hsl
    change 2*log L ≤ sqrt L
    rw [sqrt_eq_rpow]
    linarith only [(le_abs_self (log L)).trans hsl]
  have hξ' : ξ < L := by
    change ‖log L‖ ≤ ((1:ℝ)/4)*‖L‖ at hsl'
    simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hLogL.le,abs_of_nonneg hL.le] at hsl'
    change 2*log L < L
    linarith only [(le_abs_self (log L)).trans hsl',hL]
  have hcut : (cutoff W M : ℝ) ≤ L/capacity W :=
    Nat.floor_le (div_nonneg hL.le hc.le)
  have hexp : exp (-ξ) = 1/L^2 := by
    unfold ξ slack
    change exp (-(2 * log L)) = _
    rw [exp_neg,show (2:ℝ)*log L = log (L^2) by rw [log_pow]; norm_num,
      exp_log (sq_pos_of_pos hL),one_div]
  refine ⟨hξ,?_,?_⟩
  · rw [hexp]
    calc
      _ ≤ (L/capacity W)*(1/L^2) :=
        mul_le_mul_of_nonneg_right hcut (by positivity)
      _ = (1/capacity W)/L := by field_simp
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hL.le
        have h : 0 ≤ 2/capacity W+1+K := by positivity
        unfold D
        linarith only [h]
  intro d hd
  refine ⟨tail_zero_time W p d hξ',?_⟩
  let J := Nat.ceil (2*ξ/capacity W)
  have hJ : (J:ℝ) ≤ (2/capacity W+1)*sqrt L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 2*ξ/capacity W by positivity)
    have hs := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2/capacity W by positivity)
    change (J:ℝ)<2*ξ/capacity W+1 at hh
    rw [show 2*ξ/capacity W = (2/capacity W)*ξ by ring] at hh
    linarith only [hh,hs,hrs]
  let F := fun j : ℕ => exp (-(c*(j:ℝ)^2)/L)
  have hpt (j : ℕ) (hj : j < cutoff W M) :
      tail W p d (cutoff W M - 1 - j) ξ ≤ flag (j<J)+F j := by
    by_cases h : j < J
    · rw [flag,ite_eq_left h]
      have hP : IsPMF (physicalAt W d (cutoff W M-1-j)) :=
        fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw.2.2 _
      exact (eventProb_le_one hP _).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [flag,ite_eq_right h,zero_add]
      have hJ' : 2*ξ/capacity W ≤ (j:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_of_not_gt h)
      exact tail_at_reverse_index hw hc hp d hd hM1 hL hξ hξ'
        (by omega) hJ' hB (le_max_right _ _)
  rw [← Finset.sum_range_reflect]
  have hsum := Finset.sum_le_sum (fun j hj => hpt j (Finset.mem_range.mp hj))
  rw [Finset.sum_add_distrib] at hsum
  have hcnt : (∑ j ∈ Finset.range (cutoff W M), flag (j<J)) ≤ (J:ℝ) := by
    have hh (j : ℕ) : flag (j<J) = if j<J then (1:ℝ) else 0 := by unfold flag; split_ifs <;> rfl
    simp only [hh,← Finset.sum_filter]
    have hsub : ((Finset.range (cutoff W M)).filter (fun j => j<J)) ⊆ Finset.range J := by
      intro a ha
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    simpa using (show (↑(((Finset.range (cutoff W M)).filter (fun j => j<J)).card) : ℝ) ≤
      (J:ℝ) by exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_range J)))
  have hF : ∑ j ∈ Finset.range (cutoff W M), F j ≤ K*sqrt L :=
    (hGs.1.sum_le_tsum _ (fun i _ => (exp_pos _).le)).trans hGs.2
  unfold D
  nlinarith only [hsum,hcnt,hF,hJ,mul_nonneg (show 0 ≤ 1/capacity W by positivity) (sqrt_nonneg L)]


theorem correctTime_proof (W : X → Y → ℝ) : correctTime W :=
  correctTime_of_aggregate W (changeOfMeasure_of_lawComparison W (lawComparison_proof W))
    (aggregate_of_gaussian W gaussianSum_proof)

end VLF.Early
