module

public import VLFProof.AchDesignProofs
public import VLFProof.ThresholdProofs

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF.Ach

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

private theorem continuation_bounds {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 < e) :
    0 < continuationError n e ∧ continuationError n e ≤ e/2 ∧
      (n:ℝ)*continuationError n e ≤ 1/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : continuationError n e = exp (-scale n e)/2 := by
    unfold continuationError shifted
    rw [neg_add,exp_add,exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2)]
    ring
  have he' : exp (-log (1/e)) = e := by rw [one_div,log_inv,neg_neg,exp_log he]
  have h₁ : exp (-scale n e) ≤ e := by
    exact (exp_le_exp.mpr (neg_le_neg (le_max_right (log (n:ℝ)) (log (1/e))))).trans_eq he'
  have h₂ : exp (-scale n e) ≤ 1/n := by
 
    have hh := exp_le_exp.mpr (neg_le_neg (le_max_left (log (n:ℝ)) (log (1/e))))
    change exp (-scale n e) ≤ exp (-log (n:ℝ)) at hh
    simpa only [exp_neg (log (n:ℝ)),exp_log hn',one_div] using hh
  refine ⟨exp_pos _,h ▸ div_le_div_of_nonneg_right h₁ (by norm_num),?_⟩
  rw [h]
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2)) hn'.le
  exact hh.trans_eq (by field_simp)

private theorem timeBudget_ge {n : ℕ} {e : ℝ} (hn : 0 < n) (he : 0 < e) (he' : e < 1) :
    (n:ℝ) ≤ timeBudget n e := by
  have hb := (continuation_bounds hn he).2.1
  unfold timeBudget
  apply (le_div_iff₀ (sub_pos.mpr he')).mpr
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hb.trans (by linarith)) 1) (Nat.cast_nonneg _)

theorem growth_proof (W : X → Y → ℝ) : growth W := by
  intro hw hc hf K bar η hK hbar hbar' hη hη'
  have hgap := capacity_lt_cOne (⟨inferInstance,inferInstance,hw⟩ : dmc W) hc hf
  have hC1 := hc.trans hgap
  let c := capacity W * η / cOne W
  let κ := cOne W - η
  let q := 1-capacity W/cOne W
  have hc' : 0 < c := div_pos (mul_pos hc hη) hC1
  have hκ : 0 < κ := sub_pos.mpr hη'
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one₀ hC1).mpr hgap.le)
  let D := q*(1+|log κ|) + capacity W*(K+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  have hlo := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.bound (show 0 < c/(2*D) by positivity))
  filter_upwards [scale_eventually_linear_bound W hη',hlo,
    log_nat_tendsto_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hA hlin hlog hn
  intro e he
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have htime := timeBudget_ge hn0 he.1 (he.2.1.trans_lt hbar')
  have hscale := hA bar e he
  have hp : 0 < scale n e := zero_lt_one.trans_le (hlog.trans (le_max_left _ _))
  have hlogscale := log_le_log hp hscale
  rw [log_mul hκ.ne' hn'.ne'] at hlogscale
  have hlogscale' : log (scale n e) ≤ (1+|log κ|)*log n := by
    nlinarith only [hlogscale,le_abs_self (log κ),
      mul_le_mul_of_nonneg_left hlog (abs_nonneg (log κ))]
  have hmain := mul_le_mul_of_nonneg_left hscale (div_pos hc hC1).le
  have htime' := mul_le_mul_of_nonneg_left htime hc.le
  have hls := mul_le_mul_of_nonneg_left hlogscale' hq
  have hDlog := mul_le_mul_of_nonneg_left hlog (mul_nonneg hc.le (by linarith [hK.le] : 0 ≤ K+1))
  have hcoef : capacity W/cOne W * κ = capacity W-c := by
    unfold κ c
    field_simp
    <;> ring
  have ha : c*n-D*log n ≤ exponent W K n e := by
    unfold exponent D
    change (capacity W/cOne W)*scale n e ≤ (capacity W/cOne W)*(κ*n) at hmain
    rw [← mul_assoc,hcoef] at hmain
    change q*log (scale n e) ≤ q*((1+|log κ|)*log n) at hls
    change _ ≤ capacity W * timeBudget n e - capacity W/cOne W*scale n e -
      q*log (scale n e) - capacity W*(K+1)
    nlinarith only [hmain,htime',hls,hDlog]
  have hlin' : log (n:ℝ) ≤ (c/(2*D))*n := by
    have hh : |log (n:ℝ)| ≤ (c/(2*D))*|(n:ℝ)| := by
      simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs] using hlin
    rw [abs_of_nonneg (zero_le_one.trans hlog),abs_of_nonneg hn'.le] at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hlin' hD.le
  have hh' : D*(c/(2*D))*n = c*n/2 := by field_simp <;> ring
  rw [← mul_assoc,hh'] at hh
  exact ⟨ha,(show 0 < c*n-D*log n by
    linarith only [hh,mul_pos hc' hn']).trans_le ha⟩

theorem uniformWitness_proof (W : X → Y → ℝ) (hY : yavasTanInput W) (hseed : reduceSeeds W) :
    uniformWitness W := by
  intro hw hc hf
  obtain ⟨hgap,⟨p,a,r,hd⟩,_⟩ := designFacts_proof W hw hc hf
  have hC1 := hc.trans hgap
  obtain ⟨K,hK,hDuration⟩ := durationEstimate_proof W hw hc hf p a r hd
  refine ⟨p,a,r,K,hd,hK,hDuration,?_⟩
  intro bar hbar hbar'
  have hb := sub_pos.mpr hbar'
  refine ⟨by unfold loss; positivity,?_⟩
  intro η hη hη'
  obtain ⟨D,_,hg⟩ := growth_proof W hw hc hf K bar η hK hbar hbar' hη hη'
  filter_upwards [hDuration,hg,log_nat_tendsto_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hdura hγ hlog hn
  intro e he
  let s := shifted n e
  let e' := continuationError n e
  let e₀ := initialGuess n e
  let Γ := exponent W K n e
  let M := rounded Γ
  let N' := tunedDuration W p a r M s
  have he₁ := he.2.1.trans_lt hbar'
  have hden := sub_pos.mpr he₁
  have hn₀ : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
  obtain ⟨hpos,herr,hlength⟩ := continuation_bounds hn₀ he.1
  have hs : 1 < s := by
    have h : 1 ≤ scale n e := hlog.trans (le_max_left (log (n:ℝ)) (log (1/e)))
    unfold s shifted
    linarith only [h,log_pos (show (1:ℝ) < 2 by norm_num)]
  have htime := timeBudget_ge hn₀ he.1 he₁
  have hΓ := (hγ e he).2
  obtain ⟨hM,hround,hlogM⟩ := rounding_proof Γ hΓ
  have hN : N' ≤ timeBudget n e-1 := by
    have h := hdura e he.1 he₁ M hM
    have hl := div_le_div_of_nonneg_right hround hc.le
    have hΓ' : Γ/capacity W =
        timeBudget n e - scale n e/cOne W -
        (1/capacity W-1/cOne W)*log (scale n e) - (K+1) := by
      unfold Γ exponent
      field_simp
      <;> ring
    rw [hΓ'] at hl
    exact (h : N' ≤ _).trans (by linarith only [hl])
  have he'e : e' < e := lt_of_le_of_lt herr (by linarith only [he.1])
  have he'1 : e' < 1 := he'e.trans he₁
  have hden' := sub_pos.mpr he'1
  have h0 : 0 < e₀ := div_pos (sub_pos.mpr he'e) hden'
  have h01 : e₀ < 1 := (div_lt_one₀ hden').mpr (by linarith only [he₁])
  have hc₀ : 1-e₀ = (1-e)/(1-e') := by
    change 1-(e-e')/(1-e') = (1-e)/(1-e')
    field_simp [hden'.ne']
    <;> ring
  have hε : e₀+(1-e₀)*e' = e := by
    rw [hc₀]
    change (e-e')/(1-e') + (1-e)/(1-e')*e' = e
    field_simp [hden'.ne']
    <;> ring
  have hBudget : (1-e₀)*timeBudget n e = n := by
    rw [hc₀]
    change ((1-e)/(1-e'))*((n:ℝ)*(1-e')/(1-e)) = n
    field_simp [hden.ne',hden'.ne']
  have hlen : (1-e₀)*N' ≤ n := hBudget ▸
    mul_le_mul_of_nonneg_left (hN.trans (sub_le_self _ zero_le_one)) (sub_nonneg.mpr h01.le)
  obtain ⟨hg1,hg12,ha,hres,_,_⟩ := tuning_proof M s hM hs
  obtain ⟨S,d,hdreg,hdErr,hdLen⟩ := hY hw hc hf p a r hd M (gammaOne M s)
    (gammaTwo M s) (accept s) s e₀ hM hg1 hg12 ha (zero_lt_one.trans hs) h0 h01
  rw [hres] at hdErr
  obtain ⟨d',hd'reg,hd'm,hd'e⟩ := hseed hw M S d hdreg
  have had : admissible W n M e :=
    ⟨d',hn',⟨he.1.le,he₁.le⟩,hd'reg,hd'm ▸ hdLen.trans hlen,hd'e ▸ hdErr.trans_eq hε⟩
  have hCost : (n:ℝ)*capacity W/(1-e)-capacity W*timeBudget n e =
      capacity W*(n*e')/(1-e) := by
    change (n:ℝ)*capacity W/(1-e)-capacity W*((n:ℝ)*(1-e')/(1-e)) = _
    field_simp [hden.ne']
    <;> ring
  have hCost₀ : 0 ≤ (n:ℝ)*capacity W/(1-e)-capacity W*timeBudget n e := by
    rw [hCost]; positivity
  have hCost₁ : (n:ℝ)*capacity W/(1-e)-capacity W*timeBudget n e ≤
      capacity W/(2*(1-bar)) := by
    rw [hCost]
    calc
      _ ≤ (capacity W*(1/2))/(1-e) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlength hc.le) hden.le
      _ ≤ (capacity W*(1/2))/(1-bar) :=
        div_le_div_of_nonneg_left (by positivity) hb (sub_le_sub_left he.2.1 _)
      _ = _ := by field_simp [hb.ne'] <;> ring
  have hFinal : lower W n e-loss W K bar < log M := by
    apply lt_of_le_of_lt _ hlogM
    unfold lower center loss
    change _ ≤ capacity W*timeBudget n e - capacity W/cOne W*scale n e -
      (1-capacity W/cOne W)*log (scale n e) - capacity W*(K+1)
    linarith only [hCost₁]
  exact ⟨hs,hpos,herr,hlength,htime,hΓ,hM,hround,hlogM,hN,h0,h01,hlen,hε,had,hCost₀,hCost₁,hFinal⟩

end VLF.Ach
