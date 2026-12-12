module

public import VLFProof.CodeProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype Y] {M S : ℕ}
variable {W : X → Y → ℝ} {d : Scheme X Y M S}
variable {f g : Atom Y M S → ℝ}

theorem terminal_avg_mono (hW : IsChannel W) (hd : regular W d)
    (hf : integrable W d f) (hg : integrable W d g) (hl : ∀ a, f a ≤ g a) :
    avg W d f ≤ avg W d g :=
  Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hl a) (mass_nonneg hW hd a)) hf hg

theorem terminal_avg_nonneg (hW : IsChannel W) (hd : regular W d)
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ avg W d f :=
  tsum_nonneg fun a => mul_nonneg (mass_nonneg hW hd a) (hf a)

theorem terminal_integrable_add {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} {f g : Atom Y M S → ℝ}
    (hf : integrable W d f) (hg : integrable W d g) :
    integrable W d (fun a => f a + g a) := by
  unfold integrable
  simp_rw [mul_add]
  exact hf.add hg

theorem terminal_integrable_sub {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} {f g : Atom Y M S → ℝ}
    (hf : integrable W d f) (hg : integrable W d g) :
    integrable W d (fun a => f a - g a) := by
  unfold integrable
  simp_rw [mul_sub]
  exact hf.sub hg

theorem terminal_integrable_mul_left {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} {f : Atom Y M S → ℝ} (c : ℝ) (hf : integrable W d f) :
    integrable W d (fun a => c * f a) := by
  unfold integrable
  simp_rw [mul_left_comm (mass W d _) c]
  exact hf.mul_left c

theorem terminal_avg_add {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} {f g : Atom Y M S → ℝ}
    (hf : integrable W d f) (hg : integrable W d g) :
    avg W d (fun a => f a + g a) = avg W d f + avg W d g := by
  unfold avg
  simp_rw [mul_add]
  exact hf.tsum_add hg

theorem terminal_avg_sub {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} {f g : Atom Y M S → ℝ}
    (hf : integrable W d f) (hg : integrable W d g) :
    avg W d (fun a => f a - g a) = avg W d f - avg W d g := by
  unfold avg
  simp_rw [mul_sub]
  exact hf.tsum_sub hg

theorem terminal_avg_mul_left {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} (c : ℝ) (f : Atom Y M S → ℝ) :
    avg W d (fun a => c * f a) = c * avg W d f := by
  unfold avg
  simp_rw [mul_left_comm (mass W d _) c, tsum_mul_left]

theorem terminal_avg_const {X Y : Type} [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} (hd : regular W d) (c : ℝ) :
    avg W d (fun _ => c) = c := by
  unfold avg
  rw [tsum_mul_right,hd.2.2.1.tsum_eq,one_mul]

theorem terminal_integrable_flag (hW : IsChannel W) (hd : regular W d)
    (P : Atom Y M S → Prop) : integrable W d (fun a => flag (P a)) :=
  integrable_of_bounded hW hd (K := 1) fun a => by
    by_cases h : P a <;> simp [flag,h]

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by
  by_cases h : P <;> simp [flag,h]

theorem flag_le_one (P : Prop) : flag P ≤ 1 := by
  by_cases h : P <;> simp [flag,h]

theorem terminal_prob_Icc (hW : IsChannel W) (hd : regular W d) (P : Atom Y M S → Prop) :
    prob W d P ∈ Set.Icc (0:ℝ) 1 :=
  ⟨terminal_avg_nonneg hW hd fun _ => flag_nonneg _,
    (terminal_avg_mono hW hd (terminal_integrable_flag hW hd P)
      (integrable_of_bounded hW hd (K := 1) (by simp)) (fun _ => flag_le_one _)).trans_eq
        (terminal_avg_const hd 1)⟩

theorem terminal_prob_compl (hW : IsChannel W) (hd : regular W d) (P : Atom Y M S → Prop) :
    prob W d (fun a => ¬ P a) = 1 - prob W d P := by
  have h (a : Atom Y M S) : flag (¬ P a) = 1 - flag (P a) := by
    by_cases ha : P a <;> simp [flag,ha]
  unfold prob
  simp_rw [h]
  rw [terminal_avg_sub (integrable_of_bounded hW hd (K := 1) (by simp))
    (terminal_integrable_flag hW hd P),terminal_avg_const hd]

theorem terminal_prob_difference_le (hW : IsChannel W) (hd : regular W d)
    (P Q : Atom Y M S → Prop) :
    |prob W d P - prob W d Q| ≤ prob W d (fun a => ¬ (P a ↔ Q a)) := by
  unfold prob
  rw [← terminal_avg_sub (terminal_integrable_flag hW hd P) (terminal_integrable_flag hW hd Q)]
  unfold avg
  have hh (a : Atom Y M S) : |mass W d a * (flag (P a)-flag (Q a))| =
      mass W d a * flag (¬ (P a ↔ Q a)) := by
    rw [abs_mul,abs_of_nonneg (mass_nonneg hW hd a)]
    by_cases hp : P a <;> by_cases hq : Q a <;> norm_num [flag,hp,hq]
  have hz := (terminal_integrable_sub (terminal_integrable_flag hW hd P)
    (terminal_integrable_flag hW hd Q)).abs
  have hn : Summable (fun a => ‖mass W d a * (flag (P a)-flag (Q a))‖) := by
    simpa only [Real.norm_eq_abs] using hz
  simpa only [Real.norm_eq_abs,hh] using norm_tsum_le_tsum_norm hn

end VLF
