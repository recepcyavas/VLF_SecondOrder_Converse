module

public import VLFProof.Main

/-!
# Appendix A of v1.7.3

`yavasTanInput` records the cited finite-parameter bound before the new
choice of parameters. All other targets below are separate proof obligations.
Each target is a proposition, with no assertion that it has been proved.
-/

@[expose] public noncomputable section
open InfoTheory Real Filter

namespace VLF.Ach

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

/-- The positive-mass restriction implements the essential supremum. -/
def overshoot {Ω : Type} [Fintype Ω] (q Z : Ω → ℝ) : ℝ :=
  min (expect q (fun i => (max (Z i) 0) ^ 2) / expect q Z)
    (sSup {z : ℝ | ∃ i, 0 < q i ∧ Z i = z})

def communication (W : X → Y → ℝ) (p : X → ℝ) (z : X × Y) : ℝ :=
  log (W z.1 z.2 / outDist p W z.2)

def confirmation (W : X → Y → ℝ) (a r : X) (y : Y) : ℝ :=
  log (W a y / W r y)

def design (W : X → Y → ℝ) (p : X → ℝ) (a r : X) : Prop :=
  IsPMF p ∧ mutualInfoOf p W = capacity W ∧
    relEntropyReal (W a) (W r) = cOne W

/-- The choice of the input and ordered symbol pair, and the domain of b. -/
def designFacts (W : X → Y → ℝ) : Prop :=
  IsChannel W → 0 < capacity W → finiteCOne W →
    capacity W < cOne W ∧
    (∃ p a r, design W p a r) ∧
    ∀ p a r, design W p a r →
      0 < relEntropyReal (W r) (W a) ∧
      (∑ z, jointOf p W z * communication W p z) = capacity W ∧
      (∑ y, W a y * confirmation W a r y) = cOne W ∧
      (∑ y, W r y * confirmation W r a y) = relEntropyReal (W r) (W a)

def mTilde (M : ℕ) : ℝ := (M : ℝ) - 1

def residual (M : ℕ) (g₁ g₂ aA : ℝ) : ℝ :=
  mTilde M * (exp (-(g₁ + aA)) + exp (-g₂))

def duration (W : X → Y → ℝ) (p : X → ℝ) (a r : X)
    (M : ℕ) (g₁ g₂ aA aR : ℝ) : ℝ :=
  let bc := overshoot (jointOf p W) (communication W p)
  let bA := overshoot (W a) (confirmation W a r)
  let bR := overshoot (W r) (confirmation W r a)
  (g₁ + bc) / capacity W +
    (mTilde M * exp (-g₁) + exp (-aR)) * ((g₂ - g₁ + bc) / capacity W) +
    (aA + bA) / cOne W +
    mTilde M * exp (-g₁) * ((aR + bR) / relEntropyReal (W r) (W a))

/-- Yavas and Tan, IEEE TIT (2025), Th. 1, fn. 7, (65), (82)–(84).
Only finiteness of the shared seed is requested here. Every threshold and
the initial randomization probability are still free. -/
def yavasTanInput (W : X → Y → ℝ) : Prop :=
  IsChannel W → 0 < capacity W → finiteCOne W →
  ∀ p a r, design W p a r →
  ∀ (M : ℕ) (g₁ g₂ aA aR e₀ : ℝ), 2 ≤ M →
    0 < g₁ → g₁ < g₂ → 0 < aA → 0 < aR → 0 < e₀ → e₀ < 1 →
    ∃ (S : ℕ) (d : Scheme X Y M S),
      regular W d ∧
      error W d ≤ e₀ + (1 - e₀) * residual M g₁ g₂ aA ∧
      mean W d ≤ (1 - e₀) * duration W p a r M g₁ g₂ aA aR

/-- Application of Carathéodory to the two performance coordinates of a
finite mixture. Unused slots can have zero mass. -/
def reduceSeeds (W : X → Y → ℝ) : Prop :=
  IsChannel W → ∀ (M S : ℕ) (d : Scheme X Y M S), regular W d →
    ∃ d' : Scheme X Y M 3, regular W d' ∧
      mean W d' = mean W d ∧ error W d' = error W d

def shifted (n : ℕ) (e : ℝ) : ℝ := scale n e + log 2
def gammaOne (M : ℕ) (s : ℝ) : ℝ := log (mTilde M) + log s
def gammaTwo (M : ℕ) (s : ℝ) : ℝ := log (mTilde M) + s + log 2
def accept (s : ℝ) : ℝ := s + log 2 - log s

/-- Substitution of a_R = s, a_A = accept s and the two thresholds. -/
def tuning : Prop :=
  ∀ (M : ℕ) (s : ℝ), 2 ≤ M → 1 < s →
    0 < gammaOne M s ∧ gammaOne M s < gammaTwo M s ∧ 0 < accept s ∧
    residual M (gammaOne M s) (gammaTwo M s) (accept s) = exp (-s) ∧
    mTilde M * exp (-(gammaOne M s)) = 1 / s ∧
    gammaTwo M s - gammaOne M s = accept s

def tunedDuration (W : X → Y → ℝ) (p : X → ℝ) (a r : X) (M : ℕ) (s : ℝ) : ℝ :=
  duration W p a r M (gammaOne M s) (gammaTwo M s) (accept s) s

/-- The same K works for all message sizes and errors on the indicated tail. -/
def durationBound (W : X → Y → ℝ) (p : X → ℝ) (a r : X) (K : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, 0 < e → e < 1 → ∀ M : ℕ, 2 ≤ M →
    tunedDuration W p a r M (shifted n e) ≤
      log (mTilde M) / capacity W + scale n e / cOne W +
      (1 / capacity W - 1 / cOne W) * log (scale n e) + K

def durationEstimate (W : X → Y → ℝ) : Prop :=
  IsChannel W → 0 < capacity W → finiteCOne W →
    ∀ p a r, design W p a r → ∃ K : ℝ, 0 < K ∧ durationBound W p a r K

def continuationError (n : ℕ) (e : ℝ) : ℝ := exp (-(shifted n e))
def timeBudget (n : ℕ) (e : ℝ) : ℝ := (n : ℝ) * (1 - continuationError n e) / (1 - e)
def initialGuess (n : ℕ) (e : ℝ) : ℝ := (e - continuationError n e) / (1 - continuationError n e)

def exponent (W : X → Y → ℝ) (K : ℝ) (n : ℕ) (e : ℝ) : ℝ :=
  capacity W * timeBudget n e - capacity W / cOne W * scale n e -
    (1 - capacity W / cOne W) * log (scale n e) - capacity W * (K + 1)

/-- The threshold for positive Γ may depend on η. -/
def growth (W : X → Y → ℝ) : Prop :=
  IsChannel W → 0 < capacity W → finiteCOne W →
    ∀ (K bar η : ℝ), 0 < K → 0 < bar → bar < 1 → 0 < η → η < cOne W →
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, inRange W bar η n e →
      capacity W * η / cOne W * n - D * log n ≤ exponent W K n e ∧
      0 < exponent W K n e

def rounded (t : ℝ) : ℕ := 1 + Nat.floor (exp t)

def rounding : Prop :=
  ∀ t : ℝ, 0 < t →
    2 ≤ rounded t ∧ log (mTilde (rounded t)) ≤ t ∧ t < log (rounded t)

def loss (W : X → Y → ℝ) (K bar : ℝ) : ℝ :=
  capacity W * (K + 1) + capacity W / (2 * (1 - bar))

/-- The integer witness and the two budgets at one admissible pair (n,e). -/
def witness (W : X → Y → ℝ) (p : X → ℝ) (a r : X) (K bar : ℝ) (n : ℕ) (e : ℝ) : Prop :=
  let s := shifted n e
  let e' := continuationError n e
  let e₀ := initialGuess n e
  let Γ := exponent W K n e
  let M := rounded Γ
  let N' := tunedDuration W p a r M s
  1 < s ∧ 0 < e' ∧ e' ≤ e / 2 ∧ (n : ℝ) * e' ≤ 1 / 2 ∧
  (n : ℝ) ≤ timeBudget n e ∧ 0 < Γ ∧ 2 ≤ M ∧
  log (mTilde M) ≤ Γ ∧ Γ < log M ∧ N' ≤ timeBudget n e - 1 ∧
  0 < e₀ ∧ e₀ < 1 ∧ (1 - e₀) * N' ≤ n ∧ e₀ + (1 - e₀) * e' = e ∧
  admissible W n M e ∧
  0 ≤ (n : ℝ) * capacity W / (1 - e) - capacity W * timeBudget n e ∧
  (n : ℝ) * capacity W / (1 - e) - capacity W * timeBudget n e ≤ capacity W / (2 * (1 - bar)) ∧
  lower W n e - loss W K bar < log M

/-- Choose the design and K for the channel first. The final additive loss
may depend on bar. Only the eventual cutoff can depend on η. -/
def uniformWitness (W : X → Y → ℝ) : Prop :=
  IsChannel W → 0 < capacity W → finiteCOne W →
    ∃ (p : X → ℝ) (a r : X) (K : ℝ), design W p a r ∧ 0 < K ∧ durationBound W p a r K ∧
    ∀ bar : ℝ, 0 < bar → bar < 1 → 0 < loss W K bar ∧
      ∀ η : ℝ, 0 < η → η < cOne W →
        ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, inRange W bar η n e → witness W p a r K bar n e

end VLF.Ach
