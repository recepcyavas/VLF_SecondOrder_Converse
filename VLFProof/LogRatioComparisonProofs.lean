module

public import VLFProof.LogQuadraticProofs

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {Y : Type} [Fintype Y]

/-- Compare two denominators in relative entropy using a uniform lower bound on their ratio. -/
theorem relativeEntropy_sub_le_ratio_moments {P Q S : Y → ℝ}
    (hp : IsPMF P) (hq : IsPMF Q) (_hS : IsPMF S)
    (hac : AbsCont P Q) {L a : ℝ} (hL : 0 < L) (hL1 : L ≤ 1)
    (hRatio : ∀ y, L * Q y ≤ S y)
    (hSdef : ∀ y, 0 < Q y → S y = Q y * (1-a*(P y/Q y-1))) :
    relEntropyReal P S - relEntropyReal P Q ≤
      a * expect P (fun y => P y/Q y-1) +
        (a^2/(2*L^2)) * expect P (fun y => (P y/Q y-1)^2) := by
  unfold relEntropyReal expect
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hz : P y = 0
  · simp [hz]
  have hp' : 0 < P y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm hz)
  have hq' : 0 < Q y := lt_of_le_of_ne (hq.nonneg y) (fun h => hz (hac y h.symm))
  have hS' : 0 < S y := (mul_pos hL hq').trans_le (hRatio y)
  have hh : L ≤ 1-a*(P y/Q y-1) := by
    have h := hRatio y
    rw [hSdef y hq'] at h
    exact le_of_mul_le_mul_right (by simpa only [mul_comm (Q y)] using h) hq'
  have hTaylor := neg_log_one_sub_le_quadratic hL hL1 hh
  have hlog : log (P y/S y) - log (P y/Q y) = -log (1-a*(P y/Q y-1)) := by
    have h₀ : 0 < 1-a*(P y/Q y-1) := hL.trans_le hh
    rw [log_div hp'.ne' hS'.ne', log_div hp'.ne' hq'.ne', hSdef y hq',
      log_mul hq'.ne' h₀.ne']
    ring
  rw [← mul_sub,hlog]
  have hTaylor' := mul_le_mul_of_nonneg_left hTaylor hp'.le
  calc
    _ ≤ _ := hTaylor'
    _ = _ := by ring

end VLF
