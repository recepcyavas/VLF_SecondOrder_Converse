module

public import VLFProof.Model

/-! Section IV-A. These are propositions to be proved. No proof constants are postulated. -/
@[expose] public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF
variable {X Y : Type} [Fintype X] [Fintype Y]

def dmc (W : X → Y → ℝ) : Prop := Nonempty X ∧ Nonempty Y ∧ IsChannel W
def mainChannel (W : X → Y → ℝ) : Prop := dmc W ∧ 0 < capacity W ∧ finiteCOne W

/-- Definition of M* includes attainment, also at zero error and real N. -/
def operationalMaximum (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ N e : ℝ, 0 < N → e ∈ Set.Ico (0 : ℝ) 1 →
    IsGreatest (sizes W N e) (mStar W N e)

/-- Section II, including the case of unequal supports. -/
def strictCapacityGap (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → (capacity W : EReal) < maxKL W

def scale (n : ℕ) (e : ℝ) := max (log (n : ℝ)) (log (1 / e))
def inRange (W : X → Y → ℝ) (bar η : ℝ) (n : ℕ) (e : ℝ) : Prop :=
  0 < e ∧ e ≤ bar ∧ log (1 / e) ≤ (cOne W - η) * (n : ℝ)

def center (W : X → Y → ℝ) (n : ℕ) (e : ℝ) :=
  (n : ℝ) * capacity W / (1 - e) - capacity W / cOne W * scale n e
def lower (W : X → Y → ℝ) (n : ℕ) (e : ℝ) :=
  center W n e - (1 - capacity W / cOne W) * log (scale n e)
def upper (W : X → Y → ℝ) (n : ℕ) (e : ℝ) :=
  ((n : ℝ) * capacity W + binEntropy e) / (1 - e) - capacity W / cOne W * scale n e

/-- K is chosen before η. Every cutoff is before the choice of e. -/
def uniformAchievability (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
    ∀ η ∈ Set.Ioo (0 : ℝ) (cOne W), ∀ᶠ n : ℕ in atTop,
      ∀ e : ℝ, inRange W bar η n e → lower W n e - K ≤ logM W n e

def uniformConverse (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) (cOne W),
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ e : ℝ, inRange W bar η n e → logM W n e ≤ upper W n e + δ * scale n e

def uniformExpansion (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) (cOne W),
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ e : ℝ, inRange W bar η n e → |logM W n e - center W n e| ≤ δ * scale n e

/-- Theorem 1. The pairwise uniform version implies each eventually admissible sequence. -/
def fundamentalExpansion (W : X → Y → ℝ) : Prop :=
  uniformAchievability W ∧ uniformConverse W ∧ uniformExpansion W

/-- A direct sequence reading for comparison with the paper. n=0 is ignored. -/
def sequenceExpansion (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ bar ∈ Set.Ioo (0 : ℝ) 1, ∀ η ∈ Set.Ioo (0 : ℝ) (cOne W),
    ∀ e : ℕ → ℝ, (∀ n, 0 < n → 0 < e n) → (∀ᶠ n in atTop, inRange W bar η n (e n)) →
      (fun n : ℕ => logM W n (e n) - center W n (e n)) =o[atTop] (fun n : ℕ => scale n (e n))

def fixedError (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ e ∈ Set.Ioo (0 : ℝ) 1,
    (fun n : ℕ => logM W n e - ((n : ℝ) * capacity W / (1-e) -
      capacity W / cOne W * log n)) =o[atTop] (fun n : ℕ => log n)

def polynomialError (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ β : ℝ, 0 < β →
    (fun n : ℕ => let e := (n : ℝ) ^ (-β)
                  logM W n e - ((n : ℝ) * capacity W / (1-e) -
                    capacity W / cOne W * max 1 β * log n)) =o[atTop] (fun n : ℕ => log n)

/-- Exponentiating a real remainder enforces positivity, without evaluating log at zero. -/
def exponentialError (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ E ∈ Set.Ioo (0 : ℝ) (cOne W), ∀ e r : ℕ → ℝ,
    r =o[atTop] (fun n : ℕ => (n : ℝ)) →
    (∀ᶠ n in atTop, e n = exp (-E * n + r n)) →
    (fun n : ℕ => logM W n (e n) - (n : ℝ) * capacity W * (1 - E / cOne W))
      =o[atTop] (fun n : ℕ => (n : ℝ))

def threeRegimes (W : X → Y → ℝ) : Prop :=
  fixedError W ∧ polynomialError W ∧ exponentialError W

def moderateDeviations (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ r e : ℕ → ℝ, (∀ n, 0 < n → 0 < r n) → Tendsto r atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (n : ℝ) * r n / log n) atTop atTop →
    (∀ᶠ n in atTop, 0 < e n) →
    (fun n : ℕ => log (1 / e n) - cOne W / capacity W * n * r n)
      =o[atTop] (fun n : ℕ => (n : ℝ) * r n) →
    (fun n : ℕ => logM W n (e n) - (n : ℝ) * (capacity W - r n))
      =o[atTop] (fun n : ℕ => (n : ℝ) * r n)

def stopFeedback {M : ℕ} (d : Code X Y M) : Prop :=
  ∀ k v y z, d.enc k v y = d.enc k v z

def stopFeedbackUpper (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, ∀ d : Code X Y M, valid W d n e → stopFeedback d →
      log M ≤ (n : ℝ) * capacity W / (1 - e) - capacity W / cOne W * log n + δ * log n
end VLF

