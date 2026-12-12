module

public import VLFProof.CapacityProofs
public import VLFProof.FanoProofs

public noncomputable section

open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

theorem potential_eq_entropy_add_odds {p : Fin M → ℝ} (hp : interior p) :
    potential p = entropy p + odds p := by
  unfold potential entropy odds
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [log_div (by norm_num) (sub_pos.mpr (hp.2 m).2).ne',
    log_div (hp.2 m).1.ne' (sub_pos.mpr (hp.2 m).2).ne',log_one]
  ring

theorem potential_nonneg {p : Fin M → ℝ} (hp : interior p) : 0 ≤ potential p := by
  unfold potential
  refine Finset.sum_nonneg fun m _ => mul_nonneg (hp.1.nonneg m) (log_nonneg ?_)
  exact (le_div_iff₀ (sub_pos.mpr (hp.2 m).2)).mpr (by linarith [(hp.2 m).1])

theorem posterior_interior_of_sameSupport {p : Fin M → ℝ} (hp : interior p)
    {P : Fin M → Y → ℝ} (hP : IsChannel P) (hs : sameSupport P) (y : Y) :
    interior (posterior p P y) := by
  have hq := outDist_isPMF hp.1 hP
  by_cases hz : outDist p P y = 0
  · have h : posterior p P y = p := funext fun i => ite_eq_left hz
    rwa [h]
  · have hqy := lt_of_le_of_ne (hq.nonneg y) (Ne.symm hz)
    have hPpos (m : Fin M) : 0 < P m y := by
      by_contra! h
      have hm := le_antisymm h ((hP m).nonneg y)
      apply hz
      unfold outDist
      exact Finset.sum_eq_zero fun i _ => by rw [hs i m y hm,mul_zero]
    refine ⟨posterior_isChannel hp.1 hP y, fun m => ?_⟩
    have he : posterior p P y m = p m * P m y / outDist p P y := ite_eq_right hz
    rw [he]
    refine ⟨div_pos (mul_pos (hp.2 m).1 (hPpos m)) hqy,(div_lt_one₀ hqy).mpr ?_⟩
    have hex : ∃ i, i ≠ m := by
      by_contra! h
      have hsum := hp.1.sum_eq_one
      rw [Finset.sum_eq_single m (fun i _ hn => False.elim (hn (h i))) (by simp)] at hsum
      exact (hp.2 m).2.ne hsum
    obtain ⟨i,hi⟩ := hex
    have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) (fun j => p j * P j y)
      (Finset.mem_univ m)
    have hrest : 0 < ∑ j ∈ Finset.univ.erase m, p j * P j y :=
      (mul_pos (hp.2 i).1 (hPpos i)).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hp.1.nonneg j) ((hP j).nonneg _))
          (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩))
    change p m * P m y < ∑ j, p j * P j y
    linarith

@[expose] def otherWeights (p : Fin M → ℝ) (m : Fin M) : Fin M → ℝ :=
  fun j => if j = m then 0 else p j / (1-p m)

theorem otherWeights_isPMF {p : Fin M → ℝ} (hp : interior p) (m : Fin M) :
    IsPMF (otherWeights p m) := by
  have hn : 0 < 1-p m := sub_pos.mpr (hp.2 m).2
  refine ⟨fun j => ?_,?_⟩
  · unfold otherWeights
    split
    · exact le_rfl
    · exact div_nonneg (hp.1.nonneg _) hn.le
  · unfold otherWeights
    have hsum : (∑ j ∈ Finset.univ.erase m, p j) = 1-p m := by
      have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) p (Finset.mem_univ m)
      rw [hp.1.sum_eq_one] at hh
      linarith
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m), ite_eq_left rfl, add_zero]
    have he : (∑ j ∈ Finset.univ.erase m, if j = m then 0 else p j / (1-p m)) =
        ∑ j ∈ Finset.univ.erase m, p j / (1-p m) :=
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [he,← Finset.sum_div,hsum,div_self hn.ne']

theorem other_eq_outDist {Y : Type} [Fintype Y] {M : ℕ}
    (p : Fin M → ℝ) (P : Fin M → Y → ℝ) (m : Fin M) :
    other p P m = outDist (otherWeights p m) P := by
  funext y
  unfold other outDist otherWeights
  let S := Finset.univ.erase m
  have hsplit : (∑ j, p j * P j y) - p m * P m y = ∑ j ∈ S, p j * P j y := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) (fun j => p j * P j y)
      (Finset.mem_univ m)
    unfold S
    linarith
  rw [hsplit,← Finset.sum_erase_add _ _ (Finset.mem_univ m), ite_eq_left rfl,zero_mul,add_zero]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  ring

theorem other_row_dominated {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : interior p) (hP : IsChannel P) (hS : sameSupport P) (m : Fin M) :
    AbsCont (P m) (other p P m) := by
  rw [other_eq_outDist]
  have hw := otherWeights_isPMF hp m
  obtain ⟨i,hi⟩ : ∃ j, 0 < otherWeights p m j := by
    by_contra! h
    have hz (j) := le_antisymm (h j) (hw.nonneg j)
    simpa [hz] using hw.sum_eq_one
  intro y hy
  have h : otherWeights p m i * P i y ≤ outDist (otherWeights p m) P y :=
    Finset.single_le_sum (f := fun j => otherWeights p m j * P j y)
      (fun j _ => mul_nonneg (hw.nonneg j) ((hP j).nonneg y)) (Finset.mem_univ i)
  rw [hy] at h
  exact hS m i y (le_antisymm (nonpos_of_mul_nonpos_right h hi) ((hP i).nonneg y))

theorem ejs_eq_real_of_support {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : interior p) (hP : IsChannel P) (hS : sameSupport P) :
    ejs p P = (ejsReal p P : EReal) :=
  ite_eq_left (fun i _ => other_row_dominated hp hP hS i)

/-- The local potential increment equals EJS minus the Shannon information increment. -/
theorem potential_change_eq_gap (W : X → Y → ℝ) (hw : mainChannel W) (hEJS : ejsInput Y)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X) :
    change p (W ∘ x) potential = gap p (W ∘ x) ∧
      0 ≤ gap p (W ∘ x) := by
  let P := W ∘ x
  have hP : IsChannel P := fun i => hw.1.2.2 _
  have hS : sameSupport P := fun i j => (finiteCOne_iff_sameSupport W).1 hw.2.2 (x i) (x j)
  obtain ⟨hle,heq⟩ := hEJS M p P hp hP hS
  rw [ejs_eq_real_of_support hp hP hS,EReal.toReal_coe] at hle heq
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hle' := (div_le_div_iff_of_pos_right hlog).mp hle
  refine ⟨?_, sub_nonneg.mpr hle'⟩
  have ho : change p P odds = ejsReal p P := by
    have hh : updateAvg p P negativeOddsBits = -updateAvg p P odds / log 2 := by
      unfold updateAvg expect
      rw [← Finset.sum_neg_distrib,Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold negativeOddsBits
      ring
    rw [hh] at heq
    unfold negativeOddsBits at heq
    field_simp [hlog.ne'] at heq
    unfold change
    linarith only [heq]
  have hShan := (oneStepShannon_proof W hw.1 M p x hp.1).1
  have hpot : change p P potential = change p P entropy + change p P odds := by
    unfold change updateAvg expect
    rw [potential_eq_entropy_add_odds hp]
    simp_rw [potential_eq_entropy_add_odds (posterior_interior_of_sameSupport hp hP hS _),
      add_mul,Finset.sum_add_distrib]
    ring
  unfold gap
  change change p P potential = ejsReal p P - mutualInfoOf p P
  linarith only [hpot,ho,hShan]

theorem ejs_le_cOne (W : X → Y → ℝ) (hw : mainChannel W)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X) :
    ejsReal p (W ∘ x) ≤ cOne W := by
  let P := W ∘ x
  have hP : IsChannel P := fun i => hw.1.2.2 (x i)
  have hS : sameSupport P := fun i j => (finiteCOne_iff_sameSupport W).1 hw.2.2 (x i) (x j)
  have hrow (i : Fin M) : relEntropyReal (P i) (other p P i) ≤ cOne W := by
    rw [other_eq_outDist]
    have hq := otherWeights_isPMF hp i
    refine (row_to_output_KL_le_mean hq hP hS i).trans ?_
    have hh : (∑ j, otherWeights p i j * relEntropyReal (P i) (P j)) ≤
        ∑ j, otherWeights p i j * cOne W :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (rowKL_le_cOne hw.2.2 (x i) (x j)) (hq.nonneg j)
    rw [← Finset.sum_mul,hq.sum_eq_one,one_mul] at hh
    exact hh
  unfold ejsReal
  have hh : (∑ i, p i * relEntropyReal (P i) (other p P i)) ≤ ∑ i, p i * cOne W :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp.1.nonneg i)
  rw [← Finset.sum_mul,hp.1.sum_eq_one,one_mul] at hh
  exact hh

end VLF

