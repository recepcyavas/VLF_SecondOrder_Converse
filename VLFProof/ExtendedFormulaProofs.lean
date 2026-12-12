module

public import VLFProof.DivergenceProofs

/-!
# The formulas of Section II and the finite literature inputs

Only positive message weights appear in the extended sum. In particular a
singular row with zero weight is irrelevant. No common support is required
for the sum formula itself.
-/
@[expose] public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype Y] {M : ℕ}

theorem other_isPMF_of_lt_one {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : IsPMF p) (hP : IsChannel P) {i : Fin M} (hi : p i < 1) :
    IsPMF (other p P i) := by
  have hd := sub_pos.mpr hi
  refine ⟨fun y => div_nonneg (sub_nonneg.mpr ?_) hd.le,?_⟩
  · exact Finset.single_le_sum (f := fun j => p j * P j y)
      (fun j _ => mul_nonneg (hp.nonneg j) ((hP j).nonneg y)) (Finset.mem_univ i)
  · unfold other
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum,
      (outDist_isPMF hp hP).sum_eq_one,(hP i).sum_eq_one,mul_one,div_self hd.ne']

theorem other_eq_excluding (p : Fin M → ℝ) (P : Fin M → Y → ℝ) (i : Fin M) :
    other p P i = fun y => ∑ j ∈ Finset.univ.erase i, p j / (1-p i) * P j y := by
  rw [other_eq_outDist]
  funext y
  rw [outDist,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [otherWeights,ite_true,zero_mul,add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

private theorem coe_real_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ S, f i : ℝ) : EReal) = ∑ i ∈ S, (f i : EReal) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,EReal.coe_add,ih]

/-- The extended-real weighted sum of actual KL divergences in (10).
The right side omits zero prior weights before forming any products. -/
theorem ejs_eq_sum_relEntropy {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : IsPMF p) (hP : IsChannel P) (hlt : ∀ i, p i < 1) :
    ejs p P = ∑ i ∈ Finset.univ.filter (fun i => 0 < p i),
      (p i : EReal) * relEntropy (P i) (other p P i) := by
  let S := Finset.univ.filter (fun i => 0 < p i)
  by_cases h : ∀ i, 0 < p i → AbsCont (P i) (other p P i)
  · have hsum : (∑ i ∈ S, p i * relEntropyReal (P i) (other p P i)) = ejsReal p P := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hi'
      have hz : p i = 0 := le_antisymm (le_of_not_gt fun ht =>
        hi' (Finset.mem_filter.mpr ⟨hi,ht⟩)) (hp.nonneg i)
      rw [hz,zero_mul]
    rw [ejs,ite_eq_left h,← hsum,coe_real_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [relEntropy_of_absCont (h i (Finset.mem_filter.mp hi).2),EReal.coe_mul]
  · push Not at h
    obtain ⟨i,hi,hac⟩ := h
    have hi' : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩
    have hn (j : Fin M) : 0 ≤ (p j : EReal) * relEntropy (P j) (other p P j) :=
      mul_nonneg (EReal.coe_nonneg.mpr (hp.nonneg j))
        (relEntropy_nonneg (hP j) (other_isPMF_of_lt_one hp hP (hlt j)))
    rw [ejs_eq_top_iff.mpr ⟨i,hi,hac⟩,← Finset.sum_erase_add _ _ hi',
      relEntropy_eq_top_iff.mpr hac,EReal.coe_mul_top_of_pos hi]
    exact (EReal.add_top_of_ne_bot
      (EReal.bot_lt_zero.trans_le (Finset.sum_nonneg fun j _ => hn j)).ne').symm

/-- The version of (10) with the excluded-message reference written out. -/
theorem ejs_formula {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : IsPMF p) (hP : IsChannel P) (hlt : ∀ i, p i < 1) :
    ejs p P = ∑ i ∈ Finset.univ.filter (fun i => 0 < p i),
      (p i : EReal) * relEntropy (P i)
        (fun y => ∑ j ∈ Finset.univ.erase i, p j / (1-p i) * P j y) := by
  rw [ejs_eq_sum_relEntropy hp hP hlt]
  simp_rw [other_eq_excluding]

theorem chiSq_eq_sum_of_absCont {p q : Y → ℝ} (hq : IsPMF q) (hac : AbsCont p q) :
    chiSq p q = ((∑ y ∈ Finset.univ.filter (fun y => 0 < q y),
      (p y-q y)^2 / q y : ℝ) : EReal) := by
  rw [chiSq,ite_eq_left hac,InfoTheory.chiSq]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hi'
  have hz : q i = 0 := le_antisymm (le_of_not_gt fun ht =>
    hi' (Finset.mem_filter.mpr ⟨hi,ht⟩)) (hq.nonneg i)
  rw [hz,div_zero]

/-- Both domain cases of (9), including unused letters with p(y)=q(y)=0. -/
theorem chiSq_formula {p q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    chiSq p q = if ∃ y, 0 < p y ∧ q y = 0 then ⊤ else
      ((∑ y ∈ Finset.univ.filter (fun y => 0 < q y), (p y-q y)^2 / q y : ℝ) : EReal) := by
  split
  · rename_i h
    obtain ⟨y,hy,hq'⟩ := h
    exact chiSq_eq_top_iff.mpr (fun hac => hy.ne' (hac y hq'))
  · rename_i h
    exact chiSq_eq_sum_of_absCont hq (fun y hy =>
      le_antisymm (le_of_not_gt fun ht => h ⟨y,ht,hy⟩) (hp.nonneg y))

/-- The hypotheses in the EJS input force the extended divergence to be finite. -/
theorem ejsInput_iff_finite (Y : Type) [Fintype Y] :
    ejsInput Y ↔ ∀ (M : ℕ) (p : Fin M → ℝ) (P : Fin M → Y → ℝ),
      interior p → IsChannel P → sameSupport P →
      mutualInfoOf p P / log 2 ≤ ejsReal p P / log 2 ∧
      negativeOddsBits p - updateAvg p P negativeOddsBits = ejsReal p P / log 2 := by
  constructor
  · intro h M p P hp hP hS
    simpa only [ejs_eq_real_of_support hp hP hS,EReal.toReal_coe] using h M p P hp hP hS
  · intro h M p P hp hP hS
    rw [ejs_eq_real_of_support hp hP hS,EReal.toReal_coe]
    exact h M p P hp hP hS

/-- The Sibson input requires a dominating output distribution for every row. -/
theorem sibsonInput_iff_finite [Fintype X] (W : X → Y → ℝ) :
    sibsonInput W ↔
    (dmc W → ∀ (p : X → ℝ) (q : Y → ℝ), IsPMF p → IsPMF q →
      (∀ x, AbsCont (W x) q) → ∀ s : ℝ, 0 < s →
      sibson W (1+s) p ≤ log (∑ x, p x * exp (s * renyiDReal s (W x) q)) / s) := by
  constructor
  · intro h hw p q hp hq hac s hs
    simpa only [fun x => renyiD_toReal s (hac x)] using h hw p q hp hq hac s hs
  · intro h hw p q hp hq hac s hs
    simp_rw [fun x => renyiD_toReal s (hac x)]
    exact h hw p q hp hq hac s hs

end VLF

