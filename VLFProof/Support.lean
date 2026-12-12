module

public import VLFProof.Structure

/-! Lemmas 2–7. Lemma 1 is in Observation.lean. -/
@[expose] public noncomputable section
open InfoTheory Real MeasureTheory Filter
open scoped Classical ENNReal
namespace VLF
variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

def optimal (W : X → Y → ℝ) (p : X → ℝ) : Prop := IsPMF p ∧ mutualInfoOf p W = capacity W
def density (W : X → Y → ℝ) (p : X → ℝ) (x : X) (y : Y) :=
  log (W x y / outDist p W y)

/-- Only differences within a single row of the channel enter the range. -/
def bCh (W : X → Y → ℝ) (p : X → ℝ) :=
  sSup {b : ℝ | ∃ x y z, 0 < W x y ∧ 0 < W x z ∧ b = density W p x y - density W p x z}

def renyi (α : ℝ) (p : Fin M → ℝ) := log (∑ m, (p m) ^ α) / (1-α)
def sibsonRoot (W : X → Y → ℝ) (α : ℝ) (p : X → ℝ) (y : Y) :=
  (∑ x, p x * (W x y) ^ α) ^ (1 / α)
def sibson (W : X → Y → ℝ) (α : ℝ) (p : X → ℝ) :=
  α / (α-1) * log (∑ y, sibsonRoot W α p y)
def sibsonCapacity (W : X → Y → ℝ) (α : ℝ) :=
  sSup {z : ℝ | ∃ p, IsPMF p ∧ sibson W α p = z}

def sibsonMaximum (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ α : ℝ, 1 < α →
    IsGreatest {z : ℝ | ∃ p, IsPMF p ∧ sibson W α p = z} (sibsonCapacity W α)

def terminalR (W : X → Y → ℝ) (d : Code X Y M) (α : ℝ) :=
  avg W d (fun a => renyi α (terminal W d a))
def terminalH (W : X → Y → ℝ) (d : Code X Y M) :=
  avg W d (fun a => entropy (terminal W d a))

/-- Lemma 2. Both parts include zero-capacity channels. -/
def stoppedRenyi (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d → ∀ α : ℝ, 1 < α →
    log M - terminalR W d α ≤ sibsonCapacity W α * mean W d
def sibsonExcess (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ p, optimal W p → ∀ s : ℝ, 0 < s →
    sibsonCapacity W (1+s) ≤ capacity W + s * bCh W p ^ 2 / 8

def width (M : ℕ) := log ((M : ℝ) - 1)
def orderM (M : ℕ) := 1 + 2 / width M
def kappa := 1 + log ((1 + exp (-2)) / 2)
def cZero := exp 1 + exp (-1)

/-- Lemma 3. -/
def pointwiseRenyi : Prop :=
  ∀ (M : ℕ), 3 ≤ M → ∀ p : Fin M → ℝ, IsPMF p →
    renyi (orderM M) p ≤ θ p * width M - kappa * θ p * (1 - θ p) * width M + cZero

def fanoDeficit (W : X → Y → ℝ) (N : ℝ) (M : ℕ) (e : ℝ) :=
  capacity W * N + binEntropy e - (1 - e) * log M
def deficit (W : X → Y → ℝ) (d : Code X Y M) :=
  accumulated W d (fun p P => capacity W - mutualInfoOf p P)

/-- Lemma 4. Any maximizing input can be used. -/
def terminalConcentration (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∀ p, optimal W p →
    ∀ (M : ℕ) (d : Code X Y M) (N e : ℝ), valid W d N e → 3 ≤ M → e < 1 - 1 / (M : ℝ) →
      polarMoment W d ≤ (bCh W p ^ 2 * N / (4 * width M) + fanoDeficit W N M e + cZero) /
        (kappa * width M)

/-- Lemma 5. The expectation can be infinite even if there is no atom at zero. -/
def weightedLog (z : ℝ) : ℝ≥0∞ :=
  if z = 0 then ⊤ else ENNReal.ofReal ((1-z) * log (1/z))
def scalarBound : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (e : ℝ), Measurable Z → (∀ᵐ w ∂μ, Z w ∈ Set.Icc (0 : ℝ) 1) →
    (∫ w, Z w ∂μ) ≤ e →
    let v := ∫ w, Z w * (1 - Z w) ∂μ
    0 < v → v < (1-e)/4 →
      ENNReal.ofReal ((1-e-2*v) * log ((1-e-2*v)/(2*v)) - exp (-1)) ≤
        ∫⁻ w, weightedLog (Z w) ∂μ

def lambdaMin (W : X → Y → ℝ) :=
  sInf {l : ℝ | ∃ x z y, 0 < W z y ∧ l = W x y / W z y}
def cost (X : Type) [Fintype X] (r : ℝ) :=
  binEntropy r + r * log ((Fintype.card X : ℝ) - 1)
def penalty (W : X → Y → ℝ) (r : ℝ) :=
  1 / r + 1 / (2 * lambdaMin W ^ 3 * r ^ 2)
def initialL (M : ℕ) := log ((M : ℝ) / ((M : ℝ) - 1))
def terminalL (W : X → Y → ℝ) (d : Code X Y M) :=
  avg W d (fun a => potential (terminal W d a))

/-- Lemma 6. Integrability is required of the conclusion, never of the code. -/
def driftComparison (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ (M : ℕ) (d : Code X Y M), 3 ≤ M → regular W d →
    integrable W d (fun a => potential (terminal W d a)) ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), cost X r < capacity W →
      (capacity W - cost X r) / cOne W *
        max (terminalL W d - initialL M - penalty W r) 0 ≤ deficit W d

/-- Lemma 7. The decoder is the one supplied in d. -/
def correctTime (W : X → Y → ℝ) : Prop :=
  dmc W → 0 < capacity W → ∃ (K : ℝ) (m₀ : ℕ), 0 < K ∧ 2 ≤ m₀ ∧
    ∀ (M : ℕ) (d : Code X Y M), m₀ ≤ M → regular W d →
      (1 - error W d) * log M / capacity W - K * Real.sqrt (log M) ≤
        timeOn W d (fun a => estimate d a = msg a)
end VLF
