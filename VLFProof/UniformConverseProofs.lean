module

public import VLFProof.LengthPotentialProofs
public import VLFProof.ThresholdProofs
public import VLFProof.CompetitiveProofs

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Estimates valid beyond a fixed real cutoff hold uniformly at the scale of either error regime. -/
theorem eventually_at_scale {P : ℝ → Prop} (h : ∀ᶠ a in atTop, P a) :
    ∀ᶠ n : ℕ in atTop, ∀ e, P (scale n e) := by
  obtain ⟨a₀,ha⟩ := eventually_atTop.mp h
  filter_upwards [log_nat_tendsto_atTop.eventually_ge_atTop a₀] with n hn
  intro e
  exact ha _ (hn.trans (le_max_left _ _))

theorem initialL_le_log_two {M : ℕ} (hM : 2 ≤ M) : initialL M ≤ log 2 := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : 0 < (M:ℝ)-1 := by linarith
  unfold initialL
  exact log_le_log (div_pos (by linarith) hpos) ((div_le_iff₀ hpos).mpr (by linarith))

theorem cost_nonneg_of_channel {W : X → Y → ℝ} (hw : dmc W) (hc : 0 < capacity W)
    {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : 0 ≤ cost X r := by
  letI := hw.1
  have hpos := hc.trans_le (capacity_le_log_card_input hw.2.2)
  have hi : 2 ≤ Fintype.card X := by
    by_contra! h
    have h1 : Fintype.card X = 1 := by have := Fintype.card_pos (α := X); omega
    simp [h1] at hpos
  have hi' : (2:ℝ) ≤ Fintype.card X := by exact_mod_cast hi
  unfold cost
  exact add_nonneg (binEntropy_nonneg hr.1 hr.2) (mul_nonneg hr.1 (log_nonneg (by linarith)))

theorem uniformDeficit_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W) :
    uniformDeficit W := by
  intro hw bar hbar η hη δ hδ
  have hc := hw.2.1
  have hc1 : 0 < cOne W := hc.trans (capacity_lt_cOne hw.1 hc hw.2.2)
  let C := capacity W/cOne W
  have hC : 0 < C := div_pos hc hc1
  let t := δ / (4*(C+1))
  have ht : 0 < t := div_pos hδ (by positivity)
  have htC : C*(3*t) ≤ δ/2 + δ/4 := by
    have hh : t*(4*(C+1)) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,ht.le]
  obtain ⟨c,D,hc',hD,hscale⟩ := (competitiveScale_proof W) hw bar hbar η hη
  obtain ⟨K,hK,hLen⟩ := (lengthPotential_proof W hEJS hsib) hw bar hbar c C hc' hC
  have hLenNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hLen
  obtain ⟨hR,hRcost,hRpen⟩ := (thresholdLimits_proof W) hw
  have hpen := hRpen.bound ht
  have hcost := hRcost.eventually (gt_mem_nhds (show 0 < cOne W*(δ/4) by positivity))
  have hscaleLog := log_nat_tendsto_atTop.eventually
    (isLittleO_log_id_atTop.bound (show 0 < t/K by positivity))
  have hinit := log_nat_tendsto_atTop.eventually_ge_atTop (log 2/t)
  filter_upwards [hscale,hLenNat,eventually_at_scale hR,eventually_at_scale hpen,eventually_at_scale hcost,
    hscaleLog,hinit,log_nat_tendsto_atTop.eventually_ge_atTop 1] with n hn hlen hr hpen' hcost' hlog hinit' hlog1
  intro e he M d hd hu
  obtain ⟨hM,_,hwidth,_,hDef⟩ := hn e he M d hd hu
  have he' : e < 1 := he.2.1.trans_lt hbar.2
  let a := scale n e
  let r := radius a
  have hA : 0 < a := zero_lt_one.trans_le (hlog1.trans (le_max_left _ _))
  have hr' := hr e
  have hv : (1-e)*a - t*a ≤ terminalL W d := by
    by_cases h : log (1/e) ≤ log (n:ℝ)
    · have ha : a = log (n:ℝ) := max_eq_left h
      have hdef : fanoDeficit W n M e ≤ C*log n := by
        change fanoDeficit W n M e ≤ (1-e)*C*a at hDef
        rw [ha] at hDef
        exact hDef.trans (by
          have hh := mul_le_mul_of_nonneg_right (sub_le_self (1:ℝ) he.1.le)
            (mul_nonneg hC.le (zero_le_one.trans hlog1))
          nlinarith only [hh])
      have hlo := (hlen e ⟨he.1.le,he.2.1⟩ M d hd hM hwidth hdef).2.2
      have hlog' : K*log (log n) ≤ t*log n := by
        have hh : |log (log (n:ℝ))| ≤ t/K * |log (n:ℝ)| := by
          simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs] using hlog
        rw [abs_of_nonneg (zero_le_one.trans hlog1)] at hh
        have hmul := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hh) hK.le
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hK.ne'] at hmul
        linarith only [hmul]
      rw [ha]
      linarith only [hlo,hlog']
    · have ha : a = log (1/e) := max_eq_right (le_of_not_ge h)
      rw [ha]
      exact (sub_le_self _ (mul_nonneg ht.le (ha ▸ hA.le))).trans
        (reliabilityPotential_proof W hEJS hw M d n e hM hd he.1 he')
  have hp : penalty W r ≤ t*a := by
    have hh := hpen' e
    change ‖penalty W r‖ ≤ t*‖a‖ at hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hA.le] at hh
    exact (le_abs_self _).trans hh
  have hi : initialL M ≤ t*a := (initialL_le_log_two (by omega : 2 ≤ M)).trans
    ((div_le_iff₀ ht).mp hinit' |>.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
      |>.trans_eq (mul_comm _ _))
  have hcpos : 0 ≤ cost X r :=
    cost_nonneg_of_channel hw.1 hc ⟨hr'.1.1.le,hr'.1.2.le.trans (by norm_num)⟩
  have hrate : 0 ≤ (capacity W - cost X r)/cOne W :=
    div_nonneg (sub_nonneg.mpr hr'.2.le) hc1.le
  have hu : (capacity W - cost X r)/cOne W ≤ C :=
    div_le_div_of_nonneg_right (sub_le_self _ hcpos) hc1.le
  have hl : C - δ/4 ≤ (capacity W - cost X r)/cOne W := by
    have hh : cost X r < cOne W*(δ/4) := hcost' e
    unfold C
    rw [sub_div]
    have := (div_lt_iff₀ hc1).mpr (hh.trans_eq (mul_comm _ _))
    linarith
  have hBound : (1-e)*a - 3*t*a ≤
      max (terminalL W d-initialL M-penalty W r) 0 :=
    (by linarith only [hv,hp,hi] : _ ≤ terminalL W d-initialL M-penalty W r).trans (le_max_left _ _)
  have hdef := (driftComparison_proof W hEJS) hw M d hM hd.2.2.1 |>.2 r hr'.1 hr'.2
  have hloss := (mul_le_mul_of_nonneg_left hBound hrate).trans hdef
  have hlow := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr he'.le)
  have hlow' := mul_le_mul_of_nonneg_right hlow hA.le
  have hu' := mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity : 0 ≤ 3*t) hA.le)
  have htC' := mul_le_mul_of_nonneg_right htC hA.le
  have heBound := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) he.1.le)
    (show 0 ≤ δ/4*a by positivity)
  change ((1-e)*C-δ)*a ≤ deficit W d
  change _ ≤ deficit W d at hloss
  nlinarith only [hloss,hlow',hu',htC',heBound]

theorem uniformConverse_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W) :
    uniformConverse W :=
  uniformConverse_of_uniformDeficit W (operationalMaximum_proof W)
    (uniformDeficit_proof W hEJS hsib) (deficitIdentity_proof W) (competitiveScale_proof W)

end VLF
