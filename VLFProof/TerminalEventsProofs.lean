module

public import VLFProof.RegimeExpansionProofs
public import VLFProof.ConcentrationProofs
public import VLFProof.PosteriorProofs
public import VLFProof.TerminalAverageProofs

public noncomputable section
open InfoTheory MeasureTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype Y] {M : ℕ}

local instance : MeasurableSpace (Atom Y M 3) := ⊤
local instance : MeasurableSingletonClass (Atom Y M 3) := ⟨fun _ => trivial⟩

theorem risk_mem_Icc {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) (a : Atom Y M 3) : risk W d a ∈ Set.Icc (0:ℝ) 1 := by
  have hh := peak_bounds (rho_isPMF hw hd a.1 (seedAt a) a.2.2)
  exact ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩

theorem ambiguity_le_polar_pointwise (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |flag ((1:ℝ)/2 < z)-z| ≤ 2*z*(1-z) := by
  by_cases h : 1/2<z
  · rw [flag,ite_eq_left h,abs_of_nonneg (sub_nonneg.mpr hz.2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 2*z-1 by linarith only [h])]
  · rw [flag,ite_eq_right h,zero_sub,abs_neg,abs_of_nonneg hz.1]
    nlinarith only [mul_nonneg hz.1 (show 0 ≤ 1-2*z by linarith only [le_of_not_gt h])]

theorem risk_eq_of_padded_eq {W : X → Y → ℝ} {d : Code X Y M}
    {a b : Atom Y M 3} (h : padded a = padded b) : risk W d a = risk W d b :=
  congrArg θ (terminal_eq_of_padded_eq W d h)

theorem risk_integrable {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) : integrable W d (risk W d) := by
  apply integrable_of_bounded hw hd (K := 1)
  intro a
  rw [abs_of_nonneg (risk_mem_Icc hw hd a).1]
  exact (risk_mem_Icc hw hd a).2

theorem polar_integrable {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) : integrable W d (fun a => risk W d a * (1-risk W d a)) := by
  apply integrable_of_bounded hw hd (K := 1)
  intro a
  have hz := risk_mem_Icc hw hd a
  rw [abs_of_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2))]
  exact (mul_le_of_le_one_right hz.1 (by linarith only [hz.1])).trans hz.2

theorem ambiguity_error_mismatch_le {W : X → Y → ℝ} (hw : dmc W) {d : Code X Y M}
    (hd : regular W d) :
    prob W d (fun a => ¬ (ambiguous W d a ↔ wrong W d a)) ≤ 2*polarMoment W d := by
  let B := fun a => flag (ambiguous W d a)
  let Z := risk W d
  let R := fun a => flag (wrong W d a)
  let T := fun a => flag (¬ (ambiguous W d a ↔ wrong W d a))
  let V := fun a => Z a*(1-Z a)
  have hB : integrable W d B := terminal_integrable_flag hw.2.2 hd _
  have hR : integrable W d R := terminal_integrable_flag hw.2.2 hd _
  have hZ := risk_integrable hw.2.2 hd
  have hI : integrable W d (fun a => B a * R a) :=
    integrable_of_bounded hw.2.2 hd (K := 1) fun a => by
      by_cases h₁ : ambiguous W d a <;> by_cases h₂ : wrong W d a <;> simp [B,R,flag,h₁,h₂]
  have hIZ : integrable W d (fun a => B a * Z a) :=
    integrable_of_bounded hw.2.2 hd (K := 1) fun a => by
      by_cases h₁ : ambiguous W d a <;> simp [B,Z,flag,h₁,abs_of_nonneg (risk_mem_Icc hw.2.2 hd a).1,
        (risk_mem_Icc hw.2.2 hd a).2]
  have hObs (a b : Atom Y M 3) (h : padded a = padded b) : B a = B b := by
    unfold B ambiguous
    rw [risk_eq_of_padded_eq h]
  have hBR : avg W d (fun a => B a*R a) = avg W d (fun a => B a*Z a) :=
    (mapOptimality_proof W hw M d hd).2.2.2.2.2.2 B hObs hB
  have hRZ : avg W d R = avg W d Z := (mapOptimality_proof W hw M d hd).2.2.2.2.1
  have hTeq (a : Atom Y M 3) : T a = B a + R a - 2*(B a*R a) := by
    by_cases h₁ : ambiguous W d a <;> by_cases h₂ : wrong W d a <;> norm_num [T,B,R,flag,h₁,h₂]
  have hTl : avg W d T = avg W d (fun a => B a + Z a - 2*(B a*Z a)) := by
    rw [show T = _ from funext hTeq]
    rw [terminal_avg_sub (terminal_integrable_add hB hR) (terminal_integrable_mul_left 2 hI),
      terminal_avg_sub (terminal_integrable_add hB hZ) (terminal_integrable_mul_left 2 hIZ),
      terminal_avg_add hB hR,terminal_avg_add hB hZ,terminal_avg_mul_left,terminal_avg_mul_left,
      hBR,hRZ]
  change avg W d T ≤ 2*avg W d V
  rw [hTl,← terminal_avg_mul_left]
  apply terminal_avg_mono hw.2.2 hd
    (terminal_integrable_sub (terminal_integrable_add hB hZ) (terminal_integrable_mul_left 2 hIZ))
    (terminal_integrable_mul_left 2 (polar_integrable hw.2.2 hd))
  intro a
  have hz := risk_mem_Icc hw.2.2 hd a
  have hh := ambiguity_le_polar_pointwise (Z a) hz
  change |B a-Z a| ≤ _ at hh
  by_cases hb : ambiguous W d a
  · have hB : B a = 1 := ite_eq_left hb
    rw [hB,abs_of_nonneg (sub_nonneg.mpr hz.2)] at hh
    rw [hB]
    change _ ≤ 2*(Z a * (1-Z a))
    dsimp only [Z] at hh ⊢
    linarith only [hh]
  · have hB : B a = 0 := ite_eq_right hb
    rw [hB,zero_sub,abs_neg,abs_of_nonneg hz.1] at hh
    rw [hB]
    change _ ≤ 2*(Z a * (1-Z a))
    dsimp only [Z] at hh ⊢
    linarith only [hh]

theorem branch_clear_risk_le {W : X → Y → ℝ} (hw : IsChannel W)
    {d : Code X Y M} (hd : regular W d) :
    onEvent W d (clearEvent W d) (risk W d) ≤ 2*polarMoment W d := by
  have hz (a : Atom Y M 3) := risk_mem_Icc hw hd a
  have hInt : integrable W d (fun a => risk W d a * flag (clearEvent W d a)) := by
    apply integrable_of_bounded hw hd (K := 1)
    intro a
    by_cases h : clearEvent W d a
    · simpa only [flag,ite_eq_left h,mul_one,abs_of_nonneg (hz a).1] using (hz a).2
    · simp [flag,h]
  unfold onEvent polarMoment
  rw [← terminal_avg_mul_left]
  apply terminal_avg_mono hw hd hInt (terminal_integrable_mul_left 2 (polar_integrable hw hd))
  intro a
  by_cases h : clearEvent W d a
  · have h' : risk W d a ≤ 1/2 := le_of_not_gt h
    rw [flag,ite_eq_left h,mul_one]
    nlinarith only [mul_nonneg (hz a).1 (show 0 ≤ 1-2*risk W d a by linarith)]
  · rw [flag,ite_eq_right h,mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (hz a).1 (sub_nonneg.mpr (hz a).2))

theorem branch_ambiguous_success_le {W : X → Y → ℝ} (hw : IsChannel W)
    {d : Code X Y M} (hd : regular W d) :
    onEvent W d (ambiguous W d) (fun a => 1-risk W d a) ≤ 2*polarMoment W d := by
  have hz (a : Atom Y M 3) := risk_mem_Icc hw hd a
  have hInt : integrable W d (fun a => (1-risk W d a) * flag (ambiguous W d a)) := by
    apply integrable_of_bounded hw hd (K := 1)
    intro a
    by_cases h : ambiguous W d a
    · simpa only [flag,ite_eq_left h,mul_one,abs_of_nonneg (sub_nonneg.mpr (hz a).2)] using
        sub_le_self 1 (hz a).1
    · simp [flag,h]
  unfold onEvent polarMoment
  rw [← terminal_avg_mul_left]
  apply terminal_avg_mono hw hd hInt (terminal_integrable_mul_left 2 (polar_integrable hw hd))
  intro a
  by_cases h : ambiguous W d a
  · have h' : 1/2 < risk W d a := h
    rw [flag,ite_eq_left h,mul_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz a).2) (show 0 ≤ 2*risk W d a-1 by linarith)]
  · rw [flag,ite_eq_right h,mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (hz a).1 (sub_nonneg.mpr (hz a).2))

end VLF
