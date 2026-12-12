module

public import VLFProof.Drift

/-! Sections VI–VII. Express the two lower estimates without assuming a violating sequence. -/
@[expose] public noncomputable section
open InfoTheory Real Asymptotics Filter
open scoped Topology
namespace VLF
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The contradiction argument needs a uniform linear lower bound on log(M-1)
    only for codes at or above the leading converse expression. -/
def competitiveScale (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) (cOne W),
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ e, inRange W bar η n e →
      ∀ (M : ℕ) (d : Code X Y M), valid W d n e → upper W n e ≤ log M →
        3 ≤ M ∧ e < 1 - 1 / (M : ℝ) ∧ c * n ≤ width M ∧ width M ≤ D * n ∧
        fanoDeficit W n M e ≤ (1-e) * (capacity W / cOne W) * scale n e

/-- The length-dominated estimate is also needed in Theorem 2(b) with real budgets. -/
def lengthPotential (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∀ c D : ℝ, 0 < c → 0 < D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ e ∈ Set.Icc (0 : ℝ) bar,
      ∀ (M : ℕ) (d : Code X Y M), valid W d N e → 3 ≤ M → c*N ≤ width M →
        fanoDeficit W N M e ≤ D * log N →
          0 < polarMoment W d ∧ polarMoment W d ≤ K * log N / N ∧
          (1-e) * log N - K * log (log N) ≤ terminalL W d

def reliabilityPotential (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ (M : ℕ) (d : Code X Y M) (N e : ℝ), 3 ≤ M →
    valid W d N e → 0 < e → e < 1 → (1-e) * log (1/e) ≤ terminalL W d

def thresholdLimits (W : X → Y → ℝ) : Prop :=
  mainChannel W →
    (∀ᶠ a : ℝ in atTop, radius a ∈ Set.Ioo (0 : ℝ) (1/2) ∧ cost X (radius a) < capacity W) ∧
    Tendsto (fun a => cost X (radius a)) atTop (𝓝 0) ∧
    (fun a => penalty W (radius a)) =o[atTop] (fun a : ℝ => a)

/-- A lower estimate for every competitive code, not an assumption about M*. -/
def uniformDeficit (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) (cOne W),
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ e, inRange W bar η n e →
      ∀ (M : ℕ) (d : Code X Y M), valid W d n e → upper W n e ≤ log M →
        ((1-e) * (capacity W / cOne W) - δ) * scale n e ≤ deficit W d

/-- Intermediate estimates (169)–(184) on the way to (46)–(49). -/
def saturation (W : X → Y → ℝ) : Prop :=
  ∀ e s, secondOrder W e s →
    let l := fun j => log (s.N j)
    let r := fun j => radius (l j)
    let a := fun j => (1-e) * (capacity W / cOne W) * l j
    (∀ᶠ j in atTop, 3 ≤ s.M j ∧ 1 < l j ∧ r j ∈ Set.Ioo (0 : ℝ) (1/2) ∧
      cost X (r j) < capacity W) ∧
    (fun j => fanoDeficit W (s.N j) (s.M j) e - a j) =o[atTop] l ∧
    (fun j => polarMoment W (s.code j)) =O[atTop] (fun j => l j / s.N j) ∧
    (fun j => deficit W (s.code j) - a j) =o[atTop] l ∧
    (fun j => lowGap W (s.code j) (r j)) =o[atTop] l ∧
    (fun j => highGap W (s.code j) (r j) - (1-e) * l j) =o[atTop] l

/-- The conditional means discussed immediately after Theorem 2. -/
def branchMeans (W : X → Y → ℝ) : Prop :=
  ∀ e s, firstOrder W e s →
    let d := s.code
    let f := fun j (a : Atom Y (s.M j) 3) => (τ a : ℝ)
    Tendsto (fun j => conditional W (d j) (ambiguous W (d j)) (f j) / s.N j) atTop (𝓝 0) ∧
    Tendsto (fun j => conditional W (d j) (clearEvent W (d j)) (f j) / s.N j)
      atTop (𝓝 (1 / (1-e)))
end VLF
