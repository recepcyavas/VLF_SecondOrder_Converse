module

public import VLFProof.LocalRegimeProofs
public import VLFProof.RowRenyiProofs

/-! Finite formulas for the extended divergences and the strict drift in Section V-B. -/
@[expose] public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype Y] {M : ℕ}

theorem chiSq_eq_top_iff {p q : Y → ℝ} :
    chiSq p q = ⊤ ↔ ¬ AbsCont p q := by
  simp [chiSq]

theorem renyiD_eq_top_iff {p q : Y → ℝ} {s : ℝ} :
    renyiD s p q = ⊤ ↔ ¬ AbsCont p q := by
  simp [renyiD]

theorem ejs_eq_top_iff {p : Fin M → ℝ} {P : Fin M → Y → ℝ} :
    ejs p P = ⊤ ↔ ∃ i, 0 < p i ∧ ¬ AbsCont (P i) (other p P i) := by
  simp [ejs]

variable [Fintype X]

theorem renyiD_eq_real_at_capacity {W : X → Y → ℝ} {p : X → ℝ}
    (hw : dmc W) (hp : optimal W p) {s : ℝ} (hs : 0 < s) (x : X) :
    renyiD s (W x) (outDist p W) = (renyiDReal s (W x) (outDist p W) : EReal) :=
  ite_eq_left ((rowRenyi_proof W hw p hp s hs x).1)

/-- Convexity in the reference distribution gives a quantitative separation
between the information and extrinsic drift for interior priors. -/
theorem row_information_le_extrinsic {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : interior p) (hP : IsChannel P) (hS : sameSupport P) (i : Fin M) :
    relEntropyReal (P i) (outDist p P) ≤
      (1-p i) * relEntropyReal (P i) (other p P i) := by
  have hq : IsPMF (other p P i) := by
    rw [other_eq_outDist]
    exact outDist_isPMF (otherWeights_isPMF hp i) hP
  have h := relEntropyReal_convex_pair (hP i).nonneg (hP i).nonneg (hP i).nonneg
    hq.nonneg (fun _ h => h) (other_row_dominated hp hP hS i) (hp.1.nonneg i) (hp.1.le_one i)
  have h₁ : (fun y => p i*P i y+(1-p i)*P i y) = P i := by funext y; ring
  have h₂ : (fun y => p i*P i y+(1-p i)*other p P i y) = outDist p P := by
    funext y
    rw [other,mul_div_cancel₀ _ (sub_pos.mpr (hp.2 i).2).ne']
    ring
  rwa [h₁,h₂,relEntropyReal_self,mul_zero,zero_add] at h

theorem information_lt_ejs {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : interior p) (hP : IsChannel P) (hS : sameSupport P)
    (hi : 0 < mutualInfoOf p P) : mutualInfoOf p P < ejsReal p P := by
  let D := fun i => relEntropyReal (P i) (other p P i)
  have hD (i : Fin M) : 0 ≤ D i := by
    have hq : IsPMF (other p P i) := by
      rw [other_eq_outDist]
      exact outDist_isPMF (otherWeights_isPMF hp i) hP
    exact relEntropyReal_nonneg (hP i) hq (other_row_dominated hp hP hS i)
  have hb : mutualInfoOf p P ≤ ∑ i, p i * ((1-p i)*D i) := by
    rw [mutualInfoOf_eq_sum_relEntropy hp.1 hP]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (row_information_le_extrinsic hp hP hS i) (hp.1.nonneg i)
  obtain ⟨i,hi'⟩ : ∃ i, 0 < D i := by
    by_contra! h
    have hz : ∀ i, D i = 0 := fun i => le_antisymm (h i) (hD i)
    have hpos := hi.trans_le hb
    simp [hz] at hpos
  refine hb.trans_lt (Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hD j) (sub_le_self _ (hp.1.nonneg j))) (hp.1.nonneg j)
  · exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hi' (sub_lt_self _ (hp.2 i).1)) (hp.2 i).1

/-- In particular the expected drift is strictly positive even if the
information is exactly capacity and the one-use capacity deficit is zero. -/
theorem potential_drift_strict {W : X → Y → ℝ} (hw : mainChannel W) (hE : ejsInput Y)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X)
    (hi : mutualInfoOf p (W ∘ x) = capacity W) :
    0 < change p (W ∘ x) potential ∧ capacity W - mutualInfoOf p (W ∘ x) = 0 := by
  have hs : sameSupport (W ∘ x) := fun i j =>
    (finiteCOne_iff_sameSupport W).mp hw.2.2 (x i) (x j)
  rw [(potential_change_eq_gap W hw hE hp x).1]
  exact ⟨sub_pos.mpr (information_lt_ejs hp (fun i => hw.1.2.2 (x i)) hs
    (hi.symm ▸ hw.2.1)),sub_eq_zero.mpr hi.symm⟩

end VLF
