module

public import VLFProof.Support
public import InfoTheoryLib.Probability.Event
public import InfoTheoryLib.Probability.IID

/-!
# Appendix E of v1.7.3

The likelihood ratio and both laws live on the same finite coordinates,
including outputs after stopping. The decoder is the prescribed decoder.
No common-support hypothesis is used.
-/

@[expose] public noncomputable section
open InfoTheory Real Filter
open scoped Classical
namespace VLF.Early

variable {X Y : Type} [Fintype X] [Fintype Y] {M n : ℕ}

abbrev Window (Y : Type) (M n : ℕ) := (Fin 3 × Fin M) × Hist Y n

def physicalAt (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) : Window Y M n → ℝ :=
  fbLaw (prior d) W d.enc n

def referenceAt (W : X → Y → ℝ) (p : X → ℝ) (d : Code X Y M) (n : ℕ) :
    Window Y M n → ℝ :=
  prodDist (prior d) (iidPMF (outDist p W) n)

def eventProb {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  InfoTheory.prob q (Finset.univ.filter A)

def inputAt (d : Code X Y M) (z : Window Y M n) (i : Fin n) : X :=
  d.enc i.val z.1 (VLF.take i.isLt.le z.2)

def infoSum (W : X → Y → ℝ) (p : X → ℝ) (d : Code X Y M) (z : Window Y M n) : ℝ :=
  ∑ i : Fin n, density W p (inputAt d z i) (z.2 i)

def drift (W : X → Y → ℝ) (p : X → ℝ) (x : X) : ℝ :=
  expect (W x) (density W p x)

def centered (W : X → Y → ℝ) (p : X → ℝ) (d : Code X Y M) (z : Window Y M n) : ℝ :=
  ∑ i : Fin n, (density W p (inputAt d z i) (z.2 i) - drift W p (inputAt d z i))

/-- Conditioning on the full encoder history fixes the input. The martingale
identity uses the single-step transition kernel at that history. -/
def martingaleSteps (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ p, optimal W p →
    (∀ x, drift W p x = relEntropyReal (W x) (outDist p W) ∧
      drift W p x ≤ capacity W ∧
      ∀ y y', 0 < W x y → 0 < W x y' →
        |density W p x y - density W p x y'| ≤ bCh W p) ∧
    ∀ (M : ℕ) (d : Code X Y M), regular W d → ∀ (n : ℕ) (z : Window Y M n),
      expect (W (d.enc n z.1 z.2))
        (fun y => centered W p d (n := n+1) (z.1, Fin.snoc z.2 y)) = centered W p d z ∧
      infoSum W p d z - (n : ℝ) * capacity W ≤ centered W p d z

/-- Include the zero-range case, e.g. the noiseless channel. -/
def fixedTimeTail (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ p, optimal W p →
    ∀ (M : ℕ) (d : Code X Y M), regular W d → ∀ n : ℕ,
      (0 < bCh W p → 0 < n → ∀ a : ℝ, 0 < a →
        eventProb (physicalAt W d n)
          (fun z => a ≤ infoSum W p d z - (n : ℝ) * capacity W) ≤
            exp (-(2 * a ^ 2) / ((n : ℝ) * bCh W p ^ 2))) ∧
      (bCh W p = 0 → ∀ z, 0 < physicalAt W d n z →
        infoSum W p d z ≤ (n : ℝ) * capacity W)

/-- First stop by n with decision m, defined even on physically null histories. -/
def doneAs (d : Code X Y M) (u : Fin 3) (y : Hist Y n) (m : Fin M) : Prop :=
  ∃ (k : ℕ) (h : k ≤ n), VLF.first d k u (VLF.take h y) ∧ d.dec k u (VLF.take h y) = m

def truncatedDecoder (d : Code X Y M) (hM : 0 < M) (u : Fin 3) (y : Hist Y n) : Fin M :=
  if h : ∃ m, doneAs d u y m then Classical.choose h else ⟨0,hM⟩

def hit (d : Code X Y M) (z : Window Y M n) : Prop :=
  doneAs d z.1.1 z.2 z.1.2

def earlySuccess (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) : ℝ :=
  VLF.prob W d (fun a => estimate d a = msg a ∧ τ a ≤ n)

def likelihood (W : X → Y → ℝ) (p : X → ℝ) (d : Code X Y M) (z : Window Y M n) : ℝ :=
  ∏ i : Fin n, if 0 < outDist p W (z.2 i) then
      W (inputAt d z i) (z.2 i) / outDist p W (z.2 i) else 0

/-- The product identity is pointwise, while the log identity is restricted
to positive physical mass. The event B_n uses the same maps under Q_n. -/
def lawComparison (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ p, optimal W p →
    ∀ (M : ℕ) (d : Code X Y M), regular W d → ∀ n : ℕ,
      let P := physicalAt W d n
      let Q := referenceAt W p d n
      let L := likelihood W p d (n := n)
      IsPMF P ∧ IsPMF Q ∧
      (∀ z, P z = Q z * L z) ∧
      (∀ z, 0 < P z → 0 < L z ∧ log (L z) = infoSum W p d z) ∧
      (∀ (hM : 0 < M) (z : Window Y M n),
        hit d z ↔ (∃ m, doneAs d z.1.1 z.2 m) ∧ truncatedDecoder d hM z.1.1 z.2 = z.1.2) ∧
      earlySuccess W d n = eventProb P (hit d) ∧
      eventProb Q (hit d) ≤ 1 / (M : ℝ) ∧
      ∀ ξ : ℝ, 0 < ξ →
        let B := fun z => hit d z ∧ L z < (M : ℝ) * exp (-ξ)
        eventProb P B = expect Q (fun z => L z * flag (B z)) ∧
        eventProb P B ≤ (M : ℝ) * exp (-ξ) * eventProb Q (hit d) ∧
        eventProb P B ≤ exp (-ξ)

def tail (W : X → Y → ℝ) (p : X → ℝ) (d : Code X Y M) (n : ℕ) (ξ : ℝ) : ℝ :=
  eventProb (physicalAt W d n) (fun z => log M - ξ ≤ infoSum W p d z)

/-- The fixed-time change of measure includes n = 0. -/
def changeOfMeasure (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ p, optimal W p →
    ∀ (M : ℕ) (d : Code X Y M), regular W d → ∀ (n : ℕ) (ξ : ℝ), 0 < ξ →
      earlySuccess W d n ≤ tail W p d n ξ + exp (-ξ)

def cutoff (W : X → Y → ℝ) (M : ℕ) : ℕ := Nat.floor (log M / capacity W)
def slack (M : ℕ) : ℝ := 2 * log (log M)

def thresholdGap (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ᶠ M : ℕ in atTop, ∀ n j : ℕ,
    n + 1 + j = cutoff W M → 2 * slack M / capacity W ≤ j →
    capacity W * (1 + (j : ℝ)) - slack M ≤ log M - slack M - (n : ℝ) * capacity W ∧
    capacity W * j / 2 ≤ capacity W * (1 + (j : ℝ)) - slack M

def gaussianSum : Prop :=
  ∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℕ in atTop,
    let f := fun j : ℕ => exp (-(c * (j : ℝ) ^ 2) / log M)
    Summable f ∧ (∑' j, f j) ≤ K * sqrt (log M)

/-- Uniform over the codes, with the constants fixed before M and d. -/
def aggregate (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ p, optimal W p →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ M : ℕ in atTop, 0 < slack M ∧
      (cutoff W M : ℝ) * exp (-(slack M)) ≤ K / log M ∧
      ∀ d : Code X Y M, regular W d →
        tail W p d 0 (slack M) = 0 ∧
        (∑ n ∈ Finset.range (cutoff W M), tail W p d n (slack M)) ≤ K * sqrt (log M)

/-- The exact layer-cake series and its finite lower bound. -/
def layerCake (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d →
    let T := timeOn W d (fun a => estimate d a = msg a)
    HasSum (fun n : ℕ => VLF.prob W d (fun a => estimate d a = msg a ∧ n < τ a)) T ∧
    ∀ k : ℕ, (k : ℝ) * (1 - error W d) - (∑ n ∈ Finset.range k, earlySuccess W d n) ≤ T

end VLF.Early
