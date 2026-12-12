module

public import VLFProof.PotentialProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem lambdaMin_mul_row_le {X Y : Type} [Fintype X] [Fintype Y] {W : X → Y → ℝ} (hw : IsChannel W)
    (x z : X) (y : Y) : lambdaMin W * W z y ≤ W x y := by
  by_cases hz : 0 < W z y
  · let A := {l : ℝ | ∃ a b t, 0 < W b t ∧ l = W a t / W b t}
    have h₀ : BddBelow A := by
      refine ⟨0,?_⟩
      intro l hl
      obtain ⟨a,b,t,ht,he⟩ := hl
      exact he.symm ▸ div_nonneg ((hw a).nonneg _) ht.le
    have hh : lambdaMin W ≤ W x y / W z y := csInf_le h₀ ⟨x,z,y,hz,rfl⟩
    exact (le_div_iff₀ hz).mp hh
  · have hzero := le_antisymm (le_of_not_gt hz) ((hw z).nonneg y)
    simp [hzero,(hw x).nonneg y]

theorem lambdaMin_mul_mixture_le_mixture {W : X → Y → ℝ} (hw : IsChannel W)
    {p q : X → ℝ} (hp : IsPMF p) (hq : IsPMF q) (y : Y) :
    lambdaMin W * outDist q W y ≤ outDist p W y := by
  have hrow (x : X) : lambdaMin W * outDist q W y ≤ W x y := by
    unfold outDist
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ z, q z * W x y := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (lambdaMin_mul_row_le hw x z y) (hq.nonneg z)
      _ = _ := by rw [← Finset.sum_mul,hq.sum_eq_one,one_mul]
  calc
    _ = ∑ x, p x * (lambdaMin W * outDist q W y) := by
      rw [← Finset.sum_mul,hp.sum_eq_one,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hp.nonneg x)


theorem outDist_comp_action {X Y : Type} [Fintype X] [Fintype Y]
    {M : ℕ} (W : X → Y → ℝ) (p : Fin M → ℝ)
    (x : Fin M → X) (y : Y) :
    outDist p (W ∘ x) y = outDist (InfoTheory.dist p x) W y := by
  exact (sum_dist_mul p x (fun a => W a y)).symm

theorem lambdaMin_output_le_other {M : ℕ} {W : X → Y → ℝ}
    (hw : IsChannel W) {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X) (m : Fin M) (y : Y) :
    lambdaMin W * outDist p (W ∘ x) y ≤ other p (W ∘ x) m y := by
  rw [other_eq_outDist,outDist_comp_action,outDist_comp_action]
  exact lambdaMin_mul_mixture_le_mixture hw ((otherWeights_isPMF hp m).dist x) (hp.1.dist x) y

end VLF
