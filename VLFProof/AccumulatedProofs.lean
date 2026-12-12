module

public import VLFProof.StoppedDriftProofs
public import VLFProof.CapacityProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

/-- A stopped integrand evaluated at an arbitrary encoder history. -/
abbrev atHistory (f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ)
    (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) (u : Fin 3) (y : Hist Y n) :=
  f (rho W d n u y) (rowsAt W d n u y)

theorem stopped_integrable_of_history_bound {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hw : IsChannel W) (hd : regular W d)
    {f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ} {K : ℝ}
    (h : ∀ n u y, |atHistory f W d n u y| ≤ K) :
    integrable W d (stopped W d f) := by
  apply integrable_of_time_bound hw hd (K := K)
  intro a
  unfold stopped
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin a.1, K := Finset.sum_le_sum fun i _ => h i.val (seedAt a) (take i.isLt.le a.2.2)
    _ = _ := by simp [τ]

theorem accumulated_mono_history {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hw : IsChannel W) (hd : regular W d)
    {f g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (hf : integrable W d (stopped W d f)) (hg : integrable W d (stopped W d g))
    (hle : ∀ n u y, atHistory f W d n u y ≤ atHistory g W d n u y) :
    accumulated W d f ≤ accumulated W d g :=
  Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hle i.val (seedAt a) (take i.isLt.le a.2.2)) (mass_nonneg hw hd a)) hf hg

theorem accumulated_nonneg_history {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hw : IsChannel W) (hd : regular W d)
    {f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (h : ∀ n u y, 0 ≤ atHistory f W d n u y) : 0 ≤ accumulated W d f :=
  tsum_nonneg fun a => mul_nonneg (mass_nonneg hw hd a)
    (Finset.sum_nonneg fun i _ => h i.val (seedAt a) (take i.isLt.le a.2.2))

theorem accumulated_congr_history {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M}
    {f g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (h : ∀ n u y, atHistory f W d n u y = atHistory g W d n u y) :
    accumulated W d f = accumulated W d g :=
  tsum_congr fun a => congrArg (mass W d a * ·) (Finset.sum_congr rfl fun i _ => h i.val (seedAt a) (take i.isLt.le a.2.2))

theorem accumulated_add {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M}
    {f g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (hf : integrable W d (stopped W d f)) (hg : integrable W d (stopped W d g)) :
    accumulated W d (fun p P => f p P + g p P) =
      accumulated W d f + accumulated W d g := by
  unfold accumulated avg
  simp_rw [stopped,Finset.sum_add_distrib,mul_add]
  exact hf.tsum_add hg

theorem accumulated_sub {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M}
    {f g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (hf : integrable W d (stopped W d f)) (hg : integrable W d (stopped W d g)) :
    accumulated W d (fun p P => f p P - g p P) =
      accumulated W d f - accumulated W d g := by
  unfold accumulated avg
  simp_rw [stopped,Finset.sum_sub_distrib,mul_sub]
  exact hf.tsum_sub hg

theorem accumulated_const_mul {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (c : ℝ)
    (f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ) :
    accumulated W d (fun p P => c*f p P) = c * accumulated W d f := by
  unfold accumulated avg
  simp_rw [stopped,← Finset.mul_sum,mul_left_comm (mass W d _),tsum_mul_left]

theorem stopped_integrable_const_mul {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (c : ℝ) {f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (hf : integrable W d (stopped W d f)) :
    integrable W d (stopped W d (fun p P => c*f p P)) := by
  unfold integrable
  simp_rw [stopped,← Finset.mul_sum,mul_left_comm (mass W d _)]
  exact hf.mul_left c

theorem stopped_integrable_sub {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M}
    {f g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ}
    (hf : integrable W d (stopped W d f)) (hg : integrable W d (stopped W d g)) :
    integrable W d (stopped W d (fun p P => f p P-g p P)) := by
  unfold integrable
  simp_rw [stopped,Finset.sum_sub_distrib,mul_sub]
  exact hf.sub hg

end VLF
