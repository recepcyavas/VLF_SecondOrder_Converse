module

public import VLFProof.PotentialProofs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public noncomputable section
open Real Set
namespace VLF

/-- The logarithm estimate used to compare the two relative entropies in Section V. -/
theorem neg_log_one_sub_le_quadratic {L z : ℝ} (hL : 0 < L) (hL1 : L ≤ 1)
    (hz : L ≤ 1-z) :
    -log (1-z) ≤ z + z^2 / (2*L^2) := by
  let F := fun v : ℝ => v + v^2/(2*L^2) + log (1-v)
  have hden : 0 < L^2 := sq_pos_of_pos hL
  have hD (v : ℝ) (hv : v ∈ Iic (1-L)) :
      HasDerivAt F (v * (1/L^2 - 1/(1-v))) v := by
    have hpos : 0 < 1-v := by have : v ≤ 1-L := hv; linarith
    have h₁ := (hasDerivAt_id v).add (((hasDerivAt_id v).pow 2).div_const (2*L^2))
    have h₂ := (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).log hpos.ne')
    convert h₁.add h₂ using 1 <;> (try funext w) <;> simp [F, Pi.add_apply]
    field_simp [hpos.ne', hden.ne']
    ring
  have hdiff (v : ℝ) (hv : v ≤ 1-L) :
      0 ≤ (1/L^2 - 1/(1-v)) := by
    have hv' : L ≤ 1-v := by linarith
    have hpos := hL.trans_le hv'
    have hs : L^2 ≤ L := by nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hL1)]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hden (hs.trans hv'))
  have hb : z ≤ 1-L := by linarith
  have hzero : F 0 = 0 := by simp [F]
  have H : F 0 ≤ F z := by
    by_cases hpos : 0 ≤ z
    · have hmon : MonotoneOn F (Icc 0 z) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact fun v hv => (hD v (hv.2.trans hb)).continuousAt.continuousWithinAt
        · intro v hv
          exact (hD v ((interior_subset hv).2.trans hb)).differentiableAt.differentiableWithinAt
        · intro v hv
          have hv' : v ∈ Icc 0 z := interior_subset hv
          rw [(hD v (hv'.2.trans hb)).deriv]
          exact mul_nonneg hv'.1 (hdiff v (hv'.2.trans hb))
      exact hmon ⟨le_rfl,hpos⟩ ⟨hpos,le_rfl⟩ hpos
    · have hneg : z ≤ 0 := le_of_not_ge hpos
      have h0 : (0 : ℝ) ≤ 1-L := by linarith
      have hanti : AntitoneOn F (Icc z 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        · exact fun v hv => (hD v (hv.2.trans h0)).continuousAt.continuousWithinAt
        · intro v hv
          exact (hD v ((interior_subset hv).2.trans h0)).differentiableAt.differentiableWithinAt
        · intro v hv
          have hv' : v ∈ Icc z 0 := interior_subset hv
          rw [(hD v (hv'.2.trans h0)).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg hv'.2 (hdiff v (hv'.2.trans h0))
      exact hanti ⟨le_rfl,hneg⟩ ⟨hneg,le_rfl⟩ hneg
  rw [hzero] at H
  unfold F at H
  linarith

end VLF
