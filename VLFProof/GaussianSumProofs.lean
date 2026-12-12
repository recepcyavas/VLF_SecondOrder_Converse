module

public import VLFProof.UniformConverseProofs
public import VLFProof.EarlyTailProofs
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

public noncomputable section
open InfoTheory Real MeasureTheory Filter
open scoped Topology
namespace VLF.Early

theorem gaussianSum_proof : gaussianSum := by
  intro c hc
  let K := 1+sqrt (π/c)/2
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [log_nat_tendsto_atTop.eventually_ge_atTop 1] with M hM
  let L := log (M:ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hM
  let b := c / L
  have hb : 0 < b := div_pos hc hL
  let g := fun x : ℝ => exp (-b*x^2)
  have hant : AntitoneOn g (Set.Ici 0) := by
    intro x hx y hy hxy
    unfold g
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2)
      (neg_nonpos.mpr hb.le))
  have hi : IntegrableOn g (Set.Ioi 0) := (integrable_exp_neg_mul_sq hb).integrableOn
  have hn (x : ℝ) (_ : x ∈ Set.Ioi 0) : 0 ≤ g x := (exp_pos _).le
  have hs := hant.summable_of_integrableOn_Ioi_zero hi hn
  have ht := hant.tsum_le_integral hi hn
  have hg (j : ℕ) : g j = exp (-(c*(j:ℝ)^2)/L) := by unfold g b; congr 1; ring
  simp_rw [hg] at hs ht
  unfold g at ht
  simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,exp_zero,integral_gaussian_Ioi] at ht
  have hh : sqrt (π / b) = sqrt (π/c) * sqrt L := by
    unfold b
    rw [show π/(c/L) = (π/c)*L by field_simp <;> ring,sqrt_mul (by positivity)]
  rw [hh] at ht
  refine ⟨hs,ht.trans ?_⟩
  have hh' : 1 ≤ sqrt L := by simpa using sqrt_le_sqrt (show 1 ≤ L from hM)
  unfold K
  nlinarith only [hh']

end VLF.Early
