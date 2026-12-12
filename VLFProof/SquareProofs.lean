module

public import VLFProof.PotentialProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

theorem chiSq_eq_real_of_positive_weight {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : IsPMF p) (hP : IsChannel P) {i : Fin M} (hi : 0 < p i) :
    chiSq (P i) (outDist p P) = (InfoTheory.chiSq (P i) (outDist p P) : EReal) := by
  apply ite_eq_left
  intro y hy
  have h : p i * P i y ≤ outDist p P y :=
    Finset.single_le_sum (f := fun j => p j * P j y)
      (fun j _ => mul_nonneg (hp.nonneg j) ((hP j).nonneg y)) (Finset.mem_univ i)
  rw [hy] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h hi) ((hP i).nonneg y)

theorem chiSq_nonneg {p q : Y → ℝ} (hq : IsPMF q) : 0 ≤ InfoTheory.chiSq p q :=
  Finset.sum_nonneg fun y _ => div_nonneg (sq_nonneg _) (hq.nonneg y)

theorem chiSq_eq_square_div_sub {p q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hac : AbsCont p q) : InfoTheory.chiSq p q = (∑ y, (p y)^2 / q y) - 1 := by
  have h (y : Y) : (p y - q y)^2 / q y = (p y)^2 / q y - 2*p y + q y := by
    by_cases hy : q y = 0
    · simp [hy,hac y hy]
    · field_simp
      <;> ring
  unfold InfoTheory.chiSq
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum, hp.sum_eq_one,hq.sum_eq_one]
  ring

theorem square_change_eq_chiSq {W : X → Y → ℝ} (hw : mainChannel W)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X) :
    change p (W ∘ x) square = ∑ m, (p m)^2 * InfoTheory.chiSq ((W ∘ x) m) (outDist p (W ∘ x)) := by
  let P := W ∘ x
  let q := outDist p P
  have hP : IsChannel P := fun i => hw.1.2.2 (x i)
  have hq : IsPMF q := outDist_isPMF hp.1 hP
  have hac (m : Fin M) : AbsCont (P m) q := by
    intro y hy
    have hh : p m * P m y ≤ q y :=
      Finset.single_le_sum (f := fun j => p j * P j y)
        (fun j _ => mul_nonneg (hp.1.nonneg j) ((hP j).nonneg y))
        (Finset.mem_univ m)
    have he : p m * P m y = 0 :=
      le_antisymm (hy ▸ hh) (mul_nonneg (hp.1.nonneg _) ((hP m).nonneg _))
    exact (mul_eq_zero.mp he).resolve_left (hp.2 m).1.ne'
  change change p P square = ∑ m, (p m)^2 * InfoTheory.chiSq (P m) q
  unfold change updateAvg expect square
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (∑ y, (posterior p P y m)^2 * q y) - (p m)^2 = _
  have he (y : Y) : (posterior p P y m)^2 * q y = (p m)^2 * ((P m y)^2/q y) := by
    by_cases hy : q y = 0
    · simp [hy]
    · have hpq : posterior p P y m = p m * P m y / q y := ite_eq_right hy
      rw [hpq]
      field_simp
      <;> ring
  simp_rw [he,← Finset.mul_sum,chiSq_eq_square_div_sub (hP m) hq (hac m)]
  ring

theorem square_change_nonneg {W : X → Y → ℝ} (hw : mainChannel W)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X) :
    0 ≤ change p (W ∘ x) square := by
  rw [square_change_eq_chiSq hw hp]
  have hq := outDist_isPMF hp.1 (show IsChannel (W ∘ x) from fun i => hw.1.2.2 _)
  exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (chiSq_nonneg hq)

theorem square_bounds {p : Fin M → ℝ} (hp : IsPMF p) : 0 ≤ square p ∧ square p ≤ 1 := by
  unfold square
  refine ⟨Finset.sum_nonneg (fun i _ => sq_nonneg _),?_⟩
  rw [← hp.sum_eq_one]
  exact Finset.sum_le_sum fun i _ => by
    simpa [pow_two] using mul_le_of_le_one_right (hp.nonneg i) (hp.le_one i)

theorem stopped_square_change_le_one {W : X → Y → ℝ} (hw : dmc W) {d : Code X Y M}
    (hd : regular W d) :
    accumulated W d (fun p P => change p P square) ≤ 1 := by
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  letI : Nonempty (Fin M) := ⟨⟨0,hd.1⟩⟩
  have hf (p : Fin M → ℝ) (hp : IsPMF p) : |square p| ≤ 1 := by
    rw [abs_of_nonneg (square_bounds hp).1]
    exact (square_bounds hp).2
  rw [← stopped_posterior_drift hw hd square zero_le_one hf]
  have hg : avg W d (fun a => square (terminal W d a)) ≤ 1 := by
    rw [← hd.2.2.1.tsum_eq]
    apply Summable.tsum_le_tsum _ (integrable_of_bounded hw.2.2 hd (K := 1) (fun a =>
      hf _ (rho_isPMF hw.2.2 hd a.1 (seedAt a) a.2.2))) hd.2.2.1.summable
    intro a
    exact mul_le_of_le_one_right (mass_nonneg hw.2.2 hd a)
      (square_bounds (rho_isPMF hw.2.2 hd a.1 (seedAt a) a.2.2)).2
  exact (sub_le_self _ (square_bounds uniformPMF_isPMF).1).trans hg

end VLF
