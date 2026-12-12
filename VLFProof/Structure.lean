module

public import VLFProof.Main

/-! Section IV-B. There is no choice of a common probability space across codes. -/
@[expose] public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

structure Family (X Y : Type) where
  N : ℕ → ℝ
  M : ℕ → ℕ
  code : ∀ j, Code X Y (M j)

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

def ambiguous (W : X → Y → ℝ) (d : Code X Y M) (a : Atom Y M 3) : Prop :=
  1 / 2 < risk W d a
def clearEvent (W : X → Y → ℝ) (d : Code X Y M) (a : Atom Y M 3) : Prop :=
  ¬ ambiguous W d a
def onEvent (W : X → Y → ℝ) (d : Code X Y M) (B : Atom Y M 3 → Prop)
    (f : Atom Y M 3 → ℝ) := avg W d (fun a => f a * flag (B a))
def conditional (W : X → Y → ℝ) (d : Code X Y M) (B : Atom Y M 3 → Prop)
    (f : Atom Y M 3 → ℝ) := onEvent W d B f / prob W d B
def timeOn (W : X → Y → ℝ) (d : Code X Y M) (B : Atom Y M 3 → Prop) :=
  onEvent W d B (fun a => (τ a : ℝ))
def tailGiven (W : X → Y → ℝ) (d : Code X Y M) (B : Atom Y M 3 → Prop) (x : ℝ) :=
  conditional W d B (fun a => flag (x < (τ a : ℝ)))
def polarMoment (W : X → Y → ℝ) (d : Code X Y M) :=
  avg W d (fun a => risk W d a * (1 - risk W d a))

def firstOrder (W : X → Y → ℝ) (e : ℝ) (s : Family X Y) : Prop :=
  dmc W ∧ 0 < capacity W ∧ e ∈ Set.Ioo (0 : ℝ) 1 ∧
  (∀ j, valid W (s.code j) (s.N j) e) ∧ Tendsto s.N atTop atTop ∧
  Tendsto (fun j => log (s.M j) / s.N j) atTop (𝓝 (capacity W / (1-e)))

/-- (36)–(37), including the domain of all three conditional laws. -/
def terminalLimits (W : X → Y → ℝ) (e : ℝ) (s : Family X Y) : Prop :=
  let d := s.code
  Tendsto (fun j => prob W (d j) (wrong W (d j))) atTop (𝓝 e) ∧
  Tendsto (fun j => polarMoment W (d j)) atTop (𝓝 0) ∧
  Tendsto (fun j => prob W (d j) (ambiguous W (d j))) atTop (𝓝 e) ∧
  Tendsto (fun j => prob W (d j) (fun a => ¬ (ambiguous W (d j) a ↔ wrong W (d j) a)))
    atTop (𝓝 0) ∧
  (∀ᶠ j in atTop, 0 < prob W (d j) (wrong W (d j)) ∧
    0 < prob W (d j) (ambiguous W (d j)) ∧ 0 < prob W (d j) (clearEvent W (d j))) ∧
  Tendsto (fun j => conditional W (d j) (clearEvent W (d j)) (risk W (d j))) atTop (𝓝 0) ∧
  Tendsto (fun j => conditional W (d j) (ambiguous W (d j)) (fun a => 1 - risk W (d j) a))
    atTop (𝓝 0)

/-- (38)–(39). Each numerator in (38) is an unnormalized expectation. -/
def timeLimits (W : X → Y → ℝ) (s : Family X Y) : Prop :=
  let d := s.code
  Tendsto (fun j => mean W (d j) / s.N j) atTop (𝓝 1) ∧
  Tendsto (fun j => timeOn W (d j) (wrong W (d j)) / s.N j) atTop (𝓝 0) ∧
  Tendsto (fun j => timeOn W (d j) (ambiguous W (d j)) / s.N j) atTop (𝓝 0) ∧
  Tendsto (fun j => timeOn W (d j) (clearEvent W (d j)) / s.N j) atTop (𝓝 1) ∧
  ∀ ν : ℝ, 0 < ν →
    Tendsto (fun j => tailGiven W (d j) (wrong W (d j)) (ν * s.N j)) atTop (𝓝 0) ∧
    Tendsto (fun j => tailGiven W (d j) (ambiguous W (d j)) (ν * s.N j)) atTop (𝓝 0)

/-- Theorem 2(a). No common-support constraint. -/
def firstOrderStructure (W : X → Y → ℝ) : Prop :=
  ∀ e s, firstOrder W e s → terminalLimits W e s ∧ timeLimits W s

def secondOrder (W : X → Y → ℝ) (e : ℝ) (s : Family X Y) : Prop :=
  firstOrder W e s ∧ finiteCOne W ∧
  (fun j => log (s.M j) - (capacity W * s.N j / (1-e) - capacity W / cOne W * log (s.N j)))
    =o[atTop] (fun j => log (s.N j))

def radius (a : ℝ) := (a * log a) ^ (-(1 : ℝ) / 3)
def high (r : ℝ) (p : Fin M → ℝ) := 1 - r < peak p
def confTime (W : X → Y → ℝ) (d : Code X Y M) (r : ℝ) :=
  accumulated W d (fun p _ => flag (high r p))
def lowLoss (W : X → Y → ℝ) (d : Code X Y M) (r : ℝ) :=
  accumulated W d (fun p P => flag (¬ high r p) * (capacity W - mutualInfoOf p P))
def highInfo (W : X → Y → ℝ) (d : Code X Y M) (r : ℝ) :=
  accumulated W d (fun p P => flag (high r p) * mutualInfoOf p P)
def highLoss (W : X → Y → ℝ) (d : Code X Y M) (r : ℝ) :=
  accumulated W d (fun p P => flag (high r p) * (cOne W - (ejs p P).toReal))

/-- Theorem 2(b), (46)–(49). Summing over Fin τ includes use τ. -/
def secondOrderStructure (W : X → Y → ℝ) : Prop :=
  ∀ e s, secondOrder W e s →
    let l := fun j => log (s.N j)
    let r := fun j => radius (l j)
    (fun j => s.N j - mean W (s.code j)) =o[atTop] l ∧
    (fun j => confTime W (s.code j) (r j) - (1-e) / cOne W * l j) =o[atTop] l ∧
    (fun j => lowLoss W (s.code j) (r j)) =o[atTop] l ∧
    (fun j => highInfo W (s.code j) (r j)) =o[atTop] l ∧
    (fun j => highLoss W (s.code j) (r j)) =o[atTop] l

def optimalCodeStructure (W : X → Y → ℝ) : Prop :=
  firstOrderStructure W ∧ secondOrderStructure W
end VLF
