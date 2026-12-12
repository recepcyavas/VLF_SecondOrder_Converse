module

public import InfoTheoryLib.ChannelCoding.Converse
public import InfoTheoryLib.SourceCoding.Minimax
public import InfoTheoryLib.RateDistortion.BlahutArimoto
public import InfoTheoryLib.Inequalities.EntropyBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Definition 1 and the terminal law. Natural time k labels the first k outputs.
    The action at history k is channel use k+1. Nothing in this module assumes a converse. -/
@[expose] public noncomputable section
open InfoTheory Real Filter
open scoped Classical
namespace VLF

abbrev Hist (Y : Type) (n : ℕ) := Fin n → Y
abbrev Atom (Y : Type) (M S : ℕ) := Σ n : ℕ, (Fin S × Fin M) × Hist Y n

/-- S=3 in the operational definition. Larger S is for the finite-mixture reduction only. -/
structure Scheme (X Y : Type) (M S : ℕ) where
  seed : Fin S → ℝ
  enc : ∀ k, (Fin S × Fin M) → Hist Y k → X
  halt : ∀ k, Fin S → Hist Y k → Prop
  dec : ∀ k, Fin S → Hist Y k → Fin M

abbrev Code (X Y : Type) (M : ℕ) := Scheme X Y M 3

variable {X Y : Type} {M S : ℕ}
def prior (d : Scheme X Y M S) (v : Fin S × Fin M) : ℝ :=
  prodDist d.seed (uniformPMF (Fin M)) v

def take {k n : ℕ} (h : k ≤ n) (y : Hist Y n) : Hist Y k := fun i => y (Fin.castLE h i)

/-- Only the seed and outputs can enter the stop decision, even at time zero. -/
def first (d : Scheme X Y M S) (n : ℕ) (u : Fin S) (y : Hist Y n) : Prop :=
  d.halt n u y ∧ ∀ i : Fin n, ¬ d.halt i.val u (take i.isLt.le y)

def τ (a : Atom Y M S) := a.1
def seedAt (a : Atom Y M S) := a.2.1.1
def msg (a : Atom Y M S) := a.2.1.2
def estimate (d : Scheme X Y M S) (a : Atom Y M S) := d.dec a.1 (seedAt a) a.2.2

def mass (W : X → Y → ℝ) (d : Scheme X Y M S) (a : Atom Y M S) : ℝ :=
  if first d a.1 (seedAt a) a.2.2 then fbLaw (prior d) W d.enc a.1 a.2 else 0

def flag (P : Prop) : ℝ := if P then 1 else 0
def avg (W : X → Y → ℝ) (d : Scheme X Y M S) (f : Atom Y M S → ℝ) : ℝ :=
  ∑' a, mass W d a * f a
def integrable (W : X → Y → ℝ) (d : Scheme X Y M S) (f : Atom Y M S → ℝ) : Prop :=
  Summable fun a => mass W d a * f a
def prob (W : X → Y → ℝ) (d : Scheme X Y M S) (B : Atom Y M S → Prop) : ℝ :=
  avg W d (fun a => flag (B a))
def mean (W : X → Y → ℝ) (d : Scheme X Y M S) := avg W d (fun a => (τ a : ℝ))
def error (W : X → Y → ℝ) (d : Scheme X Y M S) :=
  prob W d (fun a => estimate d a ≠ msg a)

/-- A divergent real tsum defaults to zero in Lean. Both series are guarded. -/
def regular (W : X → Y → ℝ) (d : Scheme X Y M S) : Prop :=
  0 < M ∧ IsPMF d.seed ∧ HasSum (mass W d) 1 ∧ integrable W d (fun a => (τ a : ℝ))

def valid (W : X → Y → ℝ) (d : Code X Y M) (N e : ℝ) : Prop :=
  0 < N ∧ e ∈ Set.Icc (0 : ℝ) 1 ∧ regular W d ∧ mean W d ≤ N ∧ error W d ≤ e
def admissible (W : X → Y → ℝ) (N : ℝ) (M : ℕ) (e : ℝ) : Prop :=
  ∃ d : Code X Y M, valid W d N e
def sizes (W : X → Y → ℝ) (N e : ℝ) := {m : ℕ | admissible W N m e}
def mStar (W : X → Y → ℝ) (N e : ℝ) := sSup (sizes W N e)
def logM (W : X → Y → ℝ) (N e : ℝ) := log (mStar W N e : ℝ)

variable [Fintype X] [Fintype Y]
/-- Extended KL is essential for unequal row supports. -/
def maxKL (W : X → Y → ℝ) : EReal := ⨆ x : X, ⨆ z : X, relEntropy (W x) (W z)
def finiteCOne (W : X → Y → ℝ) : Prop := maxKL W < ⊤
def cOne (W : X → Y → ℝ) : ℝ := (maxKL W).toReal

/-- Channel from m to (U,Y^n). Use the same feedback recursion even after stopping. -/
def observation (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ) (m : Fin M)
    (z : Fin S × Hist Y n) : ℝ :=
  fbLaw d.seed W (fun k u => d.enc k (u,m)) n z

def rho (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ) (u : Fin S) (y : Hist Y n) :=
  posterior (uniformPMF (Fin M)) (observation W d n) (u,y)

def terminal (W : X → Y → ℝ) (d : Scheme X Y M S) (a : Atom Y M S) :=
  rho W d a.1 (seedAt a) a.2.2

def peak (p : Fin M → ℝ) := sSup (Set.range p)
def θ (p : Fin M → ℝ) := 1 - peak p
def risk (W : X → Y → ℝ) (d : Scheme X Y M S) (a : Atom Y M S) :=
  θ (terminal W d a)

/-- The fallback is unreachable since a decoder output inhabits Fin M. -/
def chooseMAP (p : Fin M → ℝ) (fallback : Fin M) : Fin M :=
  let s := Finset.univ.filter (fun m => p m = peak p)
  if h : s.Nonempty then s.min' h else fallback

def mapCode (W : X → Y → ℝ) (d : Scheme X Y M S) : Scheme X Y M S :=
  { d with dec := fun n u y => chooseMAP (rho W d n u y) (d.dec n u y) }

def wrong (W : X → Y → ℝ) (d : Scheme X Y M S) (a : Atom Y M S) :=
  estimate (mapCode W d) a ≠ msg a

/-- Extrinsic law and EJS in the finite, interior case (Sections V-B, VI, VII). -/
def other (p : Fin M → ℝ) (P : Fin M → Y → ℝ) (m : Fin M) (y : Y) :=
  (outDist p P y - p m * P m y) / (1 - p m)
def ejsReal (p : Fin M → ℝ) (P : Fin M → Y → ℝ) :=
  ∑ m, p m * relEntropyReal (P m) (other p P m)
/-- The convention after (9) applies even when the reference distribution vanishes. -/
def chiSq (p q : Y → ℝ) : EReal :=
  if AbsCont p q then (InfoTheory.chiSq p q : EReal) else ⊤

/-- (10). A singular term with positive weight makes the sum infinite.
The finite formula omits zero weights by multiplication. -/
def ejs (p : Fin M → ℝ) (P : Fin M → Y → ℝ) : EReal :=
  if ∀ i, 0 < p i → AbsCont (P i) (other p P i) then (ejsReal p P : EReal) else ⊤

def potential (p : Fin M → ℝ) := ∑ m, p m * log (1 / (1 - p m))

/-- Sum an action statistic at the pre-use posterior along one stopped path. -/
def stopped (W : X → Y → ℝ) (d : Scheme X Y M S)
    (f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ) (a : Atom Y M S) : ℝ :=
  ∑ i : Fin a.1, let y := take i.isLt.le a.2.2
                 f (rho W d i.val (seedAt a) y) (fun m => W (d.enc i.val (seedAt a,m) y))

def accumulated (W : X → Y → ℝ) (d : Scheme X Y M S)
    (f : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ) := avg W d (stopped W d f)

end VLF
