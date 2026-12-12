module

public import VLFProof.EndpointProofs

public noncomputable section

open MeasureTheory Real
open scoped Classical ENNReal
namespace VLF

/-- Appendix D. The tangent of the logarithm supplies the conditional Jensen bound. -/
theorem scalarBound_proof : scalarBound := by
  intro Ω _ μ _ Z e hZ hrange he
  dsimp only
  let v := ∫ w, Z w * (1-Z w) ∂μ
  change 0 < v → v < (1-e)/4 → _
  intro hv hv'
  let t := 1-e-2*v
  let c := (2*v)/t
  let L := log (1/c)
  let B := {w | Z w ≤ 1/2}
  let I := B.indicator (1 : Ω → ℝ)
  let J := B.indicator Z
  have ht : 0 < t := by dsimp [t]; linarith
  have hct : 0 < c := div_pos (by linarith) ht
  have hc1 : c < 1 := (div_lt_one₀ ht).mpr (by dsimp [t]; linarith)
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ hct).mpr (by simpa using hc1.le))
  have hB : MeasurableSet B := measurableSet_le hZ measurable_const
  have hiZ : Integrable Z μ := Integrable.of_mem_Icc 0 1 hZ.aemeasurable hrange
  have hiJ : Integrable J μ := hiZ.indicator hB
  have hiI : Integrable I μ := (integrable_const _).indicator hB
  have hiK : Integrable (fun w => Z w * (1-Z w)) μ := by
    refine Integrable.of_mem_Icc 0 1 (hZ.mul (measurable_const.sub hZ)).aemeasurable ?_
    filter_upwards [hrange] with w hw
    exact ⟨mul_nonneg hw.1 (sub_nonneg.mpr hw.2),
      (mul_le_of_le_one_right hw.1 (by linarith [hw.1])).trans hw.2⟩
  have hJ : (∫ w, J w ∂μ) ≤ 2*v := by
    rw [← integral_const_mul]
    apply integral_mono_ae hiJ (hiK.const_mul _)
    filter_upwards [hrange] with w hw
    by_cases hb : w ∈ B
    · have hb' : Z w ≤ 1/2 := hb
      simp only [J,Set.indicator_of_mem hb]
      nlinarith only [mul_nonneg hw.1 (show 0 ≤ 1-2*Z w by linarith)]
    · simp only [J,Set.indicator_of_notMem hb]
      exact mul_nonneg (by norm_num) (mul_nonneg hw.1 (sub_nonneg.mpr hw.2))
  have hI : t ≤ ∫ w, I w ∂μ := by
    have hh : (∫ w, 1-Z w ∂μ) ≤ (∫ w, I w + 2*(Z w * (1-Z w)) ∂μ) := by
      apply integral_mono_ae ((integrable_const _).sub hiZ) (hiI.add (hiK.const_mul _))
      filter_upwards [hrange] with w hw
      change 1 - Z w ≤ I w + 2*(Z w*(1-Z w))
      by_cases hb : w ∈ B
      · simp only [I,Set.indicator_of_mem hb,Pi.one_apply]
        linarith only [hw.1,mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
      · have hb' : 1/2 < Z w := lt_of_not_ge hb
        simp only [I,Set.indicator_of_notMem hb,zero_add]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ 2*Z w - 1 by linarith)]
    rw [integral_sub (integrable_const _) hiZ, integral_const,probReal_univ,smul_eq_mul,one_mul,
      integral_add hiI (hiK.const_mul _),integral_const_mul] at hh
    change 1 - (∫ w, Z w ∂μ) ≤ (∫ w, I w ∂μ) + 2*v at hh
    dsimp [t]
    linarith
  let H := fun w => (L+1) * I w - (1/c) * J w - exp (-1)
  have hiH : Integrable H μ := ((hiI.const_mul _).sub (hiJ.const_mul _)).sub (integrable_const _)
  have hcEq : (1/c)*(2*v) = t := by
    unfold c
    field_simp
  have hmean : t * L - exp (-1) ≤ ∫ w, H w ∂μ := by
    have h₁ := integral_sub ((hiI.const_mul (L+1)).sub (hiJ.const_mul (1/c)))
      (integrable_const (exp (-1)))
    have h₂ := integral_sub (hiI.const_mul (L+1)) (hiJ.const_mul (1/c))
    change (∫ w, H w ∂μ) =
      (∫ w, (L+1)*I w-(1/c)*J w ∂μ) - (∫ _ : Ω, exp (-1) ∂μ) at h₁
    rw [h₁,h₂,integral_const_mul,integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul]
    have hhI := mul_le_mul_of_nonneg_left hI (by linarith : 0 ≤ L+1)
    have hhJ := mul_le_mul_of_nonneg_left hJ (one_div_nonneg.mpr hct.le)
    nlinarith only [hhI,hhJ,hcEq]
  have hbound : ∀ᵐ w ∂μ, ENNReal.ofReal (H w) ≤ weightedLog (Z w) := by
    filter_upwards [hrange] with w hw
    by_cases hz : Z w = 0
    · simp [weightedLog,hz]
    have hz' : 0 < Z w := lt_of_le_of_ne hw.1 (Ne.symm hz)
    rw [weightedLog,ite_eq_right hz]
    apply ENNReal.ofReal_le_ofReal
    by_cases hb : w ∈ B
    · have hh := log_le_sub_one_of_pos (div_pos hz' hct)
      rw [log_div hz hct.ne'] at hh
      have htangent : L+1-(1/c)*Z w ≤ log (1/Z w) := by
        unfold L
        rw [one_div,log_inv,one_div,log_inv]
        simpa [div_eq_inv_mul] using (show -log c+1 - c⁻¹ * Z w ≤ -log (Z w) by
          rw [div_eq_inv_mul] at hh
          linarith only [hh])
      have htail := weighted_log_inverse_le (Z w) hw.1
      simp only [H,I,J,Set.indicator_of_mem hb,Pi.one_apply,mul_one]
      nlinarith only [htangent,htail]
    · simp only [H,I,J,Set.indicator_of_notMem hb,mul_zero,sub_zero,zero_sub]
      exact (neg_nonpos.mpr (exp_pos _).le).trans
        (mul_nonneg (sub_nonneg.mpr hw.2)
          (log_nonneg ((le_div_iff₀ hz').mpr (by simpa using hw.2))))
  have hHplus : Integrable (fun w => max (H w) 0) μ := hiH.sup (integrable_const _)
  have hmain : ENNReal.ofReal (∫ w, H w ∂μ) ≤ ∫⁻ w, weightedLog (Z w) ∂μ := by
    apply (ENNReal.ofReal_le_ofReal (integral_mono hiH hHplus (fun _ => le_max_left _ _))).trans
    rw [ofReal_integral_eq_lintegral_ofReal hHplus (ae_of_all _ (fun _ => le_max_right _ _))]
    apply lintegral_mono_ae
    filter_upwards [hbound] with w hw
    rcases le_total (H w) 0 with h | h
    · simp [max_eq_right h]
    · simpa only [max_eq_left h] using hw
  have hLc : L = log (t/(2*v)) := by
    unfold L c
    congr 1
    field_simp [show 2*v ≠ 0 by positivity]
  have hgoal := (ENNReal.ofReal_le_ofReal hmean).trans hmain
  rw [hLc] at hgoal
  exact hgoal

end VLF
