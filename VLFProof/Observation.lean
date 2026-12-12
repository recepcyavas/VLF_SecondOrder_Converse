module

public import VLFProof.Structure
public import Mathlib.Basic.Real.ENatENNReal

/-! The path law, its countable stopped image, and the posterior test of Lemma 1.
    A path need only stop almost surely. Nonstopping paths are never charged as time zero. -/
@[expose] public noncomputable section
open InfoTheory MeasureTheory
open scoped Classical ENNReal
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M S : ℕ}
abbrev Path (Y : Type) (M S : ℕ) := (Fin S × Fin M) × (ℕ → Y)
def cylinder (n : ℕ) (w : Path Y M S) : (Fin S × Fin M) × Hist Y n :=
  (w.1, fun i => w.2 i.val)

def reaches (d : Scheme X Y M S) (w : Path Y M S) (n : ℕ) : Prop :=
  first d n w.1.1 (cylinder n w).2
def stops (d : Scheme X Y M S) (w : Path Y M S) := ∃ n, reaches d w n
def hitTime (d : Scheme X Y M S) (w : Path Y M S) : ℕ∞ :=
  if h : stops d w then (Nat.find h : ℕ∞) else ⊤

def decision (d : Scheme X Y M S) (w : Path Y M S) : Option (Fin M) :=
  if h : stops d w then
    some (d.dec (Nat.find h) w.1.1 (cylinder (Nat.find h) w).2)
  else none

/-- The natural index used in finite-history integrals. Its interpretation as a
decoding time requires a stopping witness, supplied by timeIndex_eq_of_reaches. -/
def timeIndex (d : Scheme X Y M S) (w : Path Y M S) : ℕ :=
  (hitTime d w).toNat
def decisionAtIndex (d : Scheme X Y M S) (w : Path Y M S) :=
  d.dec (timeIndex d w) w.1.1 (cylinder (timeIndex d w) w).2

def padded (a : Atom Y M S) : Fin S × (ℕ → Option Y) :=
  (seedAt a, fun i => if h : i < a.1 then some (a.2.2 ⟨i,h⟩) else none)

section
variable [MeasurableSpace Y]

def physical (W : X → Y → ℝ) (d : Scheme X Y M S) (μ : Measure (Path Y M S)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ n z,
    μ.real {w | cylinder n w = z} = fbLaw (prior d) W d.enc n z

/-- Consistent causal cylinders admit a probability measure. -/
def pathExistence (W : X → Y → ℝ) : Prop := MeasurableSingletonClass Y →
  dmc W → ∀ (M S : ℕ) (d : Scheme X Y M S), 0 < M → IsPMF d.seed →
    ∃ μ : Measure (Path Y M S), physical W d μ

/-- Each canonical law agrees on every terminal atom. The equality for the mean
    is used only on the integrable, almost-surely stopping domain. -/
def finiteTerminalLaw (W : X → Y → ℝ) : Prop := MeasurableSingletonClass Y →
  dmc W → ∀ (M S : ℕ) (d : Scheme X Y M S), 0 < M → IsPMF d.seed →
    ∀ μ : Measure (Path Y M S), physical W d μ →
      (∀ a : Atom Y M S,
        μ.real {w | reaches d w a.1 ∧ cylinder a.1 w = a.2} = mass W d a) ∧
      (regular W d ↔ (∀ᵐ w ∂μ, stops d w) ∧ Integrable (fun w => (timeIndex d w : ℝ)) μ) ∧
      (regular W d →
        mean W d = ∫ w, (timeIndex d w : ℝ) ∂μ ∧
        error W d = μ.real {w | decisionAtIndex d w ≠ w.1.2})

/-- A decoder stopping rule expressed by measurable stopping events can be
    written using history indicators. Ω may carry extra randomness. -/
def historyRepresentation : Prop := MeasurableSingletonClass Y →
  ∀ (Ω : Type) (U : Ω → Fin 3) (Yout : Ω → ℕ → Y) (T : Ω → ℕ),
    (∀ n, @MeasurableSet Ω (MeasurableSpace.comap
      (fun w => (U w, fun i : Fin n => Yout w i.val)) inferInstance) {w | T w = n}) →
    ∃ h : ∀ n, Fin 3 → Hist Y n → Prop, ∀ w n, (T w = n ↔ h n (U w) (fun i => Yout w i.val))

local instance optionDiscrete (A : Type) : MeasurableSpace (Option A) := ⊤

abbrev observed (Y : Type) (M S : ℕ) : MeasurableSpace (Atom Y M S) :=
  MeasurableSpace.comap padded inferInstance

/-- (56)–(60). The test against every G-event specifies a version of conditional probability. -/
def paddedPosterior (W : X → Y → ℝ) : Prop := MeasurableSingletonClass Y →
  dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d →
    @Measurable _ _ (observed Y M 3) _ τ ∧
    @Measurable _ _ (observed Y M 3) _ (estimate d) ∧
    ∀ m : Fin M,
      @Measurable _ _ (observed Y M 3) _ (fun a => terminal W d a m) ∧
      ∀ B : Set (Atom Y M 3), @MeasurableSet _ (observed Y M 3) B →
        prob W d (fun a => msg a = m ∧ a ∈ B) =
          avg W d (fun a => terminal W d a m * flag (a ∈ B))
end

def mapOptimality (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d →
    (∀ n u y, let p := rho W d n u y
              IsPMF p ∧ IsLeast {m | p m = peak p} ((mapCode W d).dec n u y)) ∧
    regular W (mapCode W d) ∧ mean W (mapCode W d) = mean W d ∧
    error W (mapCode W d) = prob W d (wrong W d) ∧
    prob W d (wrong W d) = avg W d (risk W d) ∧ avg W d (risk W d) ≤ error W d ∧
    ∀ f : Atom Y M 3 → ℝ, (∀ a b, padded a = padded b → f a = f b) →
      integrable W d f → onEvent W d (wrong W d) f = avg W d (fun a => f a * risk W d a)
end VLF

