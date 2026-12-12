module

public import VLFProof.SquareProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF

variable {Y : Type} [Fintype Y]

theorem likelihood_first_chiSq_moment {P Q : Y → ℝ} (hp : IsPMF P) (hq : IsPMF Q)
    (hac : AbsCont P Q) :
    expect P (fun y => P y / Q y - 1) = InfoTheory.chiSq P Q := by
  rw [chiSq_eq_square_div_sub hp hq hac]
  unfold expect
  simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib,hp.sum_eq_one]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem likelihood_second_chiSq_moment {P Q : Y → ℝ} (_hp : IsPMF P) (hq : IsPMF Q)
    (hac : AbsCont P Q) {L : ℝ} (hL : 0 < L) (hRatio : ∀ y, L * P y ≤ Q y) :
    expect P (fun y => (P y / Q y - 1)^2) ≤ InfoTheory.chiSq P Q / L := by
  unfold expect InfoTheory.chiSq
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hy : Q y = 0
  · simp [hy,hac y hy]
  · have hq' : 0 < Q y := lt_of_le_of_ne (hq.nonneg y) (Ne.symm hy)
    have hr : P y ≤ Q y / L := (le_div_iff₀ hL).mpr (by simpa [mul_comm] using hRatio y)
    calc
      _ ≤ (P y / Q y - 1)^2 * (Q y/L) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = _ := by field_simp

end VLF

