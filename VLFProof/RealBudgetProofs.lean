module

public import VLFProof.RegimeExpansionProofs

/-! Real expected-time budgets in Definition 1. Monotonicity in the
budget gives a sandwich at the two adjacent integers. For stop feedback
only the upper comparison is needed, and it uses the converse alone. -/
@[expose] public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

def realFixedError (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ e ∈ Set.Ioo (0:ℝ) 1,
    (fun N : ℝ => logM W N e - (N * capacity W / (1-e) -
      capacity W / cOne W * log N)) =o[atTop] (fun N : ℝ => log N)

def realStopFeedbackUpper (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ e ∈ Set.Ioo (0:ℝ) 1, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, ∀ d : Code X Y M, valid W d N e → stopFeedback d →
      log M ≤ N * capacity W / (1-e) - capacity W / cOne W * log N + δ * log N

omit [Fintype X] [Fintype Y] in
theorem valid_budget_mono {W : X → Y → ℝ} {M : ℕ} {d : Code X Y M}
    {N T e : ℝ} (hd : valid W d N e) (h : N ≤ T) : valid W d T e :=
  ⟨hd.1.trans_le h,hd.2.1,hd.2.2.1,hd.2.2.2.1.trans h,hd.2.2.2.2⟩

theorem logM_budget_mono {W : X → Y → ℝ} (hw : dmc W) {e N T : ℝ}
    (he : e ∈ Set.Ico (0:ℝ) 1) (hN : 0 < N) (h : N ≤ T) : logM W N e ≤ logM W T e := by
  obtain ⟨d,hd⟩ := (operationalMaximum_proof W hw N e hN he).1
  have hsize : mStar W N e ≤ mStar W T e :=
    (operationalMaximum_proof W hw T e (hN.trans_le h) he).2 ⟨d,valid_budget_mono hd h⟩
  exact log_le_log (by exact_mod_cast hd.2.2.1.1) (by exact_mod_cast hsize)

/-- In the upper bound the subtraction of B log N improves on rounding up.
For the remainder use log ⌈N⌉ ≤ log N + log 2. -/
private theorem ceil_upper {A B N δ x : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < δ)
    (hn : 1 ≤ N) (hl : A / (δ/2) + log 2 ≤ log N)
    (hx : x ≤ (⌈N⌉₊ : ℝ) * A - B*log (⌈N⌉₊ : ℝ) + (δ/2)*log (⌈N⌉₊ : ℝ)) :
    x ≤ N*A - B*log N + δ*log N := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hU := (Nat.ceil_lt_add_one hN.le).le
  have hL : N ≤ (⌈N⌉₊ : ℝ) := Nat.le_ceil N
  have hlog : log (⌈N⌉₊ : ℝ) ≤ log N + log 2 := by
    rw [← log_mul hN.ne' (by norm_num)]
    exact log_le_log (hN.trans_le hL) (by linarith only [hn,hU])
  have ht : 0 < δ / 2 := by positivity
  have hA := (div_le_iff₀ ht).mp (le_sub_iff_add_le.mpr hl)
  have h₁ := mul_le_mul_of_nonneg_right hU ha
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log hN hL) hb
  have h₃ := mul_le_mul_of_nonneg_left hlog ht.le
  linarith only [hx,hA,h₁,h₂,h₃]

private theorem floor_lower {A B N δ x : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < δ)
    (hn : 1 ≤ N) (hl : A / (δ/2) + log 2 ≤ log N)
    (hx : (⌊N⌋₊ : ℝ) * A - B*log (⌊N⌋₊ : ℝ) - (δ/2)*log (⌊N⌋₊ : ℝ) ≤ x) :
    N*A - B*log N - δ*log N ≤ x := by
  have hf : 1 ≤ ⌊N⌋₊ := (Nat.one_le_floor_iff _).mpr hn
  have hp : 0 < (⌊N⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊N⌋₊ from hf)
  have hU : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le (zero_le_one.trans hn)
  have hL : N ≤ (⌊N⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one N).le
  have ht : 0 < δ / 2 := by positivity
  have hA := (div_le_iff₀ ht).mp ((le_add_of_nonneg_right
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans hl)
  have h₁ := mul_le_mul_of_nonneg_right hL ha
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log hp hU) hb
  have h₃ := mul_le_mul_of_nonneg_left (log_le_log hp hU) ht.le
  linarith only [hx,hA,h₁,h₂,h₃]

/-- Every admissible stop-feedback code at N is admissible at ⌈N⌉. -/
theorem realStopFeedbackUpper_of_integer (W : X → Y → ℝ)
    (hu : stopFeedbackUpper W) : realStopFeedbackUpper W := by
  intro hw e he δ hδ
  let A := capacity W / (1-e)
  let B := capacity W / cOne W
  have ha : 0 ≤ A := div_nonneg hw.2.1.le (sub_nonneg.mpr he.2.le)
  have hb : 0 ≤ B := div_nonneg hw.2.1.le
    (hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)).le
  have hi := hu hw e he (δ/2) (by positivity)
  filter_upwards [(tendsto_nat_ceil_atTop (α := ℝ)).eventually hi,
    eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop
      (A/(δ/2)+log 2)] with N hceil hn hl
  intro M d hd hs
  have h := hceil M d (valid_budget_mono hd (Nat.le_ceil N)) hs
  rw [mul_div_assoc] at h ⊢
  exact ceil_upper ha hb hδ hn hl h

theorem realFixedError_of_integer (W : X → Y → ℝ) (hu : fixedError W) : realFixedError W := by
  intro hw e he
  let A := capacity W / (1-e)
  let B := capacity W / cOne W
  have ha : 0 ≤ A := div_nonneg hw.2.1.le (sub_nonneg.mpr he.2.le)
  have hb : 0 ≤ B := div_nonneg hw.2.1.le
    (hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)).le
  have he' : e ∈ Set.Ico (0:ℝ) 1 := ⟨he.1.le,he.2⟩
  apply IsLittleO.of_bound
  intro δ hδ
  have hbound : ∀ᶠ n : ℕ in atTop,
      |logM W n e - ((n:ℝ)*A-B*log n)| ≤ δ/2 * log n := by
    filter_upwards [(hu hw e he).bound (show 0 < δ/2 by positivity),
      eventually_ge_atTop (1:ℕ)] with n hn h1
    have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast h1)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl,mul_div_assoc,A,B] using hn
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually hbound,
    (tendsto_nat_ceil_atTop (α := ℝ)).eventually hbound,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (A/(δ/2)+log 2)] with N hfloor hceil hn hl
  have hf : 1 ≤ ⌊N⌋₊ := (Nat.one_le_floor_iff _).mpr hn
  have hp : 0 < (⌊N⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊N⌋₊ from hf)
  have hN := zero_lt_one.trans_le hn
  have hL := logM_budget_mono hw.1 he' hp (Nat.floor_le hN.le)
  have hU := logM_budget_mono hw.1 he' hN (Nat.le_ceil N)
  have h₁ := (abs_le.mp hfloor).1
  have h₂ := (abs_le.mp hceil).2
  have hlow := floor_lower (x := logM W N e) ha hb hδ hn hl (by linarith only [hL,h₁])
  have hhigh := ceil_upper (x := logM W N e) ha hb hδ hn hl (by linarith only [hU,h₂])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hn),mul_div_assoc]
  change |logM W N e - (N*A-B*log N)| ≤ δ*log N
  exact abs_le.mpr ⟨by linarith only [hlow],by linarith only [hhigh]⟩

theorem realStopFeedbackUpper_proof (W : X → Y → ℝ) (hEJS : ejsInput Y)
    (hsib : sibsonInput W) : realStopFeedbackUpper W :=
  realStopFeedbackUpper_of_integer W
    (stopFeedbackUpper_of_uniform W (uniformConverse_proof W hEJS hsib))

theorem realFixedError_proof (W : X → Y → ℝ) (hEJS : ejsInput Y)
    (hsib : sibsonInput W) (hYT : Ach.yavasTanInput W) : realFixedError W :=
  realFixedError_of_integer W
    (fixedError_of_uniform W (fundamentalExpansion_proof W hEJS hsib hYT).2.2)

end VLF
