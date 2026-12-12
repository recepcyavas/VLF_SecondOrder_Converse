module

public import VLFProof.Support

/-! The one-use inputs and local obligations behind Lemmas 2–6. -/
@[expose] public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF
variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

def sameSupport (W : X → Y → ℝ) : Prop := ∀ x z, AbsCont (W x) (W z)
def interior (p : Fin M → ℝ) : Prop := IsPMF p ∧ ∀ i, 0 < p i ∧ p i < 1
def square (p : Fin M → ℝ) := ∑ i, (p i) ^ 2
def odds (p : Fin M → ℝ) := ∑ i, p i * log (p i / (1 - p i))
def updateAvg (p : Fin M → ℝ) (P : Fin M → Y → ℝ) (f : (Fin M → ℝ) → ℝ) :=
  expect (outDist p P) (fun y => f (posterior p P y))
def change (p : Fin M → ℝ) (P : Fin M → Y → ℝ) (f : (Fin M → ℝ) → ℝ) :=
  updateAvg p P f - f p

/-- Naghshvar, Javidi and Wigger, Lemma 2, restricted to the interior.
    Their U is negative average log-odds, with units converted to bits here. -/
def negativeOddsBits (p : Fin M → ℝ) := -odds p / log 2
def ejsInput (Y : Type) [Fintype Y] : Prop :=
  ∀ (M : ℕ) (p : Fin M → ℝ) (P : Fin M → Y → ℝ),
    interior p → IsChannel P → sameSupport P →
      mutualInfoOf p P / log 2 ≤ (ejs p P).toReal / log 2 ∧
      negativeOddsBits p - updateAvg p P negativeOddsBits = (ejs p P).toReal / log 2

def renyiDReal (s : ℝ) (p q : Y → ℝ) :=
  log (∑ y, if 0 < q y then (p y) ^ (1+s) * (q y) ^ (-s) else 0) / s

/-- Order 1+s, s positive, with the convention after (236). -/
def renyiD (s : ℝ) (p q : Y → ℝ) : EReal :=
  if AbsCont p q then (renyiDReal s p q : EReal) else ⊤

theorem renyiD_toReal {p q : Y → ℝ} (s : ℝ) (hac : AbsCont p q) :
    (renyiD s p q).toReal = renyiDReal s p q := by
  rw [renyiD,ite_eq_left hac,EReal.toReal_coe]

/-- Sibson, Th. 2.2 and Cor. 2.3, evaluation at a dominating center.
    In nats (equivalently, multiply the two sides in bits by log 2). -/
def sibsonInput (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (p : X → ℝ) (q : Y → ℝ), IsPMF p → IsPMF q →
    (∀ x, AbsCont (W x) q) → ∀ s : ℝ, 0 < s →
      sibson W (1+s) p ≤ log (∑ x, p x * exp (s * (renyiD s (W x) q).toReal)) / s

def tilt (α : ℝ) (p : Fin M → ℝ) (m : Fin M) := (p m) ^ α / (∑ j, (p j) ^ α)
def normalizedRoot (W : X → Y → ℝ) (α : ℝ) (p : X → ℝ) (y : Y) :=
  sibsonRoot W α p y / (∑ z, sibsonRoot W α p z)

/-- Appendix B. The input to Sibson is the pushforward of the tilted posterior. -/
def oneStepRenyi (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (p : Fin M → ℝ) (x : Fin M → X) (α : ℝ), IsPMF p → 1 < α →
    let P := W ∘ x
    let q := outDist p P
    let a := dist (tilt α p) x
    let b := normalizedRoot W α a
    IsPMF a ∧ IsPMF b ∧ AbsCont q b ∧
    -change p P (renyi α) = sibson W α a - α / (α-1) * relEntropyReal q b ∧
    -change p P (renyi α) ≤ sibsonCapacity W α

def rowRenyi (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ p, optimal W p → ∀ s : ℝ, 0 < s → ∀ x,
    AbsCont (W x) (outDist p W) ∧
    renyiDReal s (W x) (outDist p W) = log (expect (W x) (fun y => exp (s * density W p x y))) / s ∧
    renyiDReal s (W x) (outDist p W) ≤ capacity W + s * bCh W p ^ 2 / 8

def comparisonExample : Prop :=
  ∀ (M : ℕ), 3 ≤ M → ∀ (i : Fin M) (s : ℝ), 0 < s →
    let p : Fin M → ℝ := fun j => if j = i then 1/2 else 1/(2*((M : ℝ)-1))
    IsPMF p ∧ θ p = 1/2 ∧ entropy p - renyi (1+s) p = log (cosh (s * width M / 2)) / s ∧
    entropy p - renyi (orderM M) p = kappa * width M / 2

def psi (t : ℝ) := -(1 : ℝ) / 2 * log (1 - t + exp (-2) * t)
def endpointPenalty : Prop :=
  0 < kappa ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1,
    kappa * t * (1-t) ≤ kappa * min t (1-t) ∧ kappa * min t (1-t) ≤ t - psi t) ∧
  ∀ M : ℕ, 3 ≤ M → ∀ p : Fin M → ℝ, IsPMF p →
    renyi (orderM M) p ≤ width M * psi (θ p) + cZero

/-- This recursion is only asserted at a positive observation, including its seed. -/
def bayesStep (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d → ∀ n u y z,
    let obs := observation W d (n+1)
    let past := rho W d n u y
    let P := fun m => W (d.enc n (u,m) y)
    0 < outDist (uniformPMF (Fin M)) obs (u, Fin.snoc y z) →
      0 < outDist past P z ∧ rho W d (n+1) u (Fin.snoc y z) = posterior past P z

def oneStepShannon (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (p : Fin M → ℝ) (x : Fin M → X), IsPMF p →
    let P := W ∘ x
    (-change p P entropy) = mutualInfoOf p P ∧
    mutualInfoOf p P = ∑ m, p m * relEntropyReal (P m) (outDist p P) ∧
    0 ≤ mutualInfoOf p P ∧ mutualInfoOf p P ≤ capacity W

def stoppedShannon (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d →
    integrable W d (stopped W d mutualInfoOf) ∧
    log M - terminalH W d = accumulated W d mutualInfoOf ∧
    terminalH W d ≤ binEntropy (error W d) + error W d * width M ∧
    (1 - error W d) * log M ≤ capacity W * mean W d + binEntropy (error W d)

def deficitIdentity (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M : ℕ) (d : Code X Y M) (N e : ℝ), valid W d N e → 3 ≤ M → e < 1 - 1/(M : ℝ) →
    let slack := binEntropy e + e * log M - terminalH W d
    fanoDeficit W N M e = capacity W * (N - mean W d) + deficit W d + slack ∧
    0 ≤ slack ∧ 0 ≤ deficit W d ∧ deficit W d ≤ fanoDeficit W N M e

def supportFacts (W : X → Y → ℝ) : Prop :=
  dmc W → (finiteCOne W ↔ sameSupport W) ∧
    (finiteCOne W → 0 < lambdaMin W ∧ lambdaMin W ≤ 1 ∧
      ∀ (M : ℕ) (d : Code X Y M), 2 ≤ M → regular W d →
        ∀ n u y, interior (rho W d n u y))

def gap (p : Fin M → ℝ) (P : Fin M → Y → ℝ) := ejsReal p P - mutualInfoOf p P

def oneStepDrifts (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ (M : ℕ) (p : Fin M → ℝ) (x : Fin M → X), interior p →
    let P := W ∘ x
    potential p = entropy p + odds p ∧
    (1 - θ p) * log (1 / θ p) ≤ potential p ∧
    change p P potential = gap p P ∧ 0 ≤ gap p P ∧ ejsReal p P ≤ cOne W ∧
    change p P square = ∑ m, p m ^ 2 * (chiSq (P m) (outDist p P)).toReal ∧
    0 ≤ change p P square ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) (1/2),
      (¬ high r p → gap p P ≤ penalty W r * change p P square) ∧
      (high r p → mutualInfoOf p P ≤ cost X r)

/-- The lambda power in the second term is three. -/
def oneMessage (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ (M : ℕ) (p : Fin M → ℝ) (x : Fin M → X), interior p → ∀ m,
    let P := W ∘ x
    let q := outDist p P
    let t := p m / (1 - p m)
    let l := fun y => P m y / q y - 1
    expect (P m) l = InfoTheory.chiSq (P m) q ∧
    expect (P m) (fun y => (l y)^2) ≤ InfoTheory.chiSq (P m) q / lambdaMin W ∧
    relEntropyReal (P m) (other p P m) - relEntropyReal (P m) q ≤
      (t + t^2 / (2 * lambdaMin W ^ 3)) * InfoTheory.chiSq (P m) q

def lowGap (W : X → Y → ℝ) (d : Code X Y M) (r : ℝ) :=
  accumulated W d (fun p P => flag (¬ high r p) * gap p P)
def highGap (W : X → Y → ℝ) (d : Code X Y M) (r : ℝ) :=
  accumulated W d (fun p P => flag (high r p) * gap p P)

def stoppedDrifts (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ (M : ℕ) (d : Code X Y M), 3 ≤ M → regular W d →
    integrable W d (stopped W d ejsReal) ∧ integrable W d (stopped W d gap) ∧
    accumulated W d (fun p P => change p P square) ≤ 1 ∧
    ∀ r ∈ Set.Ioo (0 : ℝ) (1/2), cost X r < capacity W →
      0 ≤ lowGap W d r ∧ lowGap W d r ≤ penalty W r ∧
      terminalL W d - initialL M ≤ lowGap W d r + highGap W d r ∧
      highGap W d r / cOne W ≤ confTime W d r ∧
      confTime W d r ≤ deficit W d / (capacity W - cost X r) ∧
      cOne W * confTime W d r - highGap W d r = highLoss W d r + highInfo W d r
end VLF
