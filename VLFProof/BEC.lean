module

public import VLFProof.Main
public import InfoTheoryLib.Books.CoverThomas.Chapter7
public import InfoTheoryLib.SourceCoding.Huffman

/-! Section IV-C and Section VIII. Attainment is part of the minimum. -/
@[expose] public noncomputable section
open InfoTheory InfoTheory.CoverThomas Real Filter Asymptotics
open scoped Classical
namespace VLF.BEC

abbrev Erased := Option Bool
def k (M : ℕ) := Nat.log 2 M
def ell (M : ℕ) : ℝ := (k M : ℝ) + 2 * (1 - (2 : ℝ) ^ k M / M)
def total (M : ℕ) := (M : ℝ) * ell M
def transmit (M : ℕ) (e : ℝ) := ((M : ℝ) * (1-e) - 1) / ((M : ℝ) - 1)
def optimum (M : ℕ) (δ e : ℝ) := transmit M e * (ell M / (1-δ))
def lengths (M : ℕ) (δ e : ℝ) : Set ℝ :=
  {t | ∃ d : Code Bool Erased M, regular (bec δ) d ∧
    error (bec δ) d ≤ e ∧ mean (bec δ) d = t}

/-- Theorem 3. Both implications apply at the shared endpoint. -/
def minimumLength : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ δ ∈ Set.Ico (0 : ℝ) 1, ∀ e : ℝ,
    (e ∈ Set.Icc (0 : ℝ) (1 - 1 / (M : ℝ)) → IsLeast (lengths M δ e) (optimum M δ e)) ∧
    (e ∈ Set.Icc (1 - 1 / (M : ℝ)) 1 → IsLeast (lengths M δ e) 0)

def fixedErrorExpansion : Prop :=
  ∀ δ ∈ Set.Ico (0 : ℝ) 1, ∀ e ∈ Set.Ico (0 : ℝ) 1,
    (fun N : ℝ => logM (bec δ) N e - N * capacity (bec δ) / (1-e))
      =O[atTop] (fun _ : ℝ => (1 : ℝ))

/-- The uniform prefix-length evaluation, including the singleton, and the exact step at powers of 2. -/
def uniformPrefixLength : Prop :=
  ∀ s : ℕ, 1 ≤ s → IsLeast
    {t : ℝ | ∃ c : Fin s → List Bool, IsPrefixCode c ∧ t = ∑ i, ((c i).length : ℝ)} (total s)
def pathIncrement : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    let diff := total (s+1) / s - total s / ((s : ℝ) - 1)
    diff = ((2 : ℝ) ^ (k s + 1) - ((k s : ℝ) + 2)) / (s * ((s : ℝ) - 1)) ∧ 0 < diff

variable {M : ℕ}
def countWords (t : Fin M → List Bool) := (Finset.univ.image t).card
def distinctPrefix (t : Fin M → List Bool) : Prop :=
  ∀ i j, List.IsPrefix (t i) (t j) → t i = t j

/-- Repeated transcripts are allowed. Equality forces one or M distinct words. -/
def pathwiseLength : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ t : Fin M → List Bool, distinctPrefix t →
    let K := countWords t
    let L := (∑ m, ((t m).length : ℝ)) / (M : ℝ)
    let B := ((K : ℝ) - 1) / ((M : ℝ) - 1) * ell M
    B ≤ L ∧ (B = L → K = 1 ∨ K = M)

def received {n : ℕ} (y : Hist Erased n) := (List.ofFn y).filterMap id
def receivedMean (δ : ℝ) (d : Code Bool Erased M) :=
  avg (bec δ) d (fun a => ((received a.2.2).length : ℝ))

/-- A common erasure pattern b fixes the received history for each message. -/
def follows (d : Code Bool Erased M) (u : Fin 3) (b : ℕ → Bool) (m : Fin M)
    (n : ℕ) (y : Hist Erased n) : Prop :=
  first d n u y ∧ ∀ i : Fin n,
    y i = if b i.val then some (d.enc i.val (u,m) (VLF.take i.isLt.le y)) else none

def counterfactualPrefix : Prop :=
  ∀ (M : ℕ) (d : Code Bool Erased M) (u : Fin 3) (b : ℕ → Bool)
    (n : Fin M → ℕ) (y : ∀ m, Hist Erased (n m)),
    (∀ m, follows d u b m (n m) (y m)) →
    let t := fun m => received (y m)
    let g := fun m => d.dec (n m) u (y m)
    distinctPrefix t ∧ (∀ i j, t i = t j → g i = g j) ∧
      (Finset.univ.filter (fun m => g m = m)).card ≤ countWords t

def stoppedCount : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ δ ∈ Set.Ico (0 : ℝ) 1, ∀ d : Code Bool Erased M,
    regular (bec δ) d →
      receivedMean δ d = (1-δ) * mean (bec δ) d ∧
      transmit M (error (bec δ) d) * ell M ≤ receivedMean δ d

/-- Published input from Devassy et al., ITW 2016, (13) at zero error. -/
def devassyZeroInput : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ δ ∈ Set.Ico (0 : ℝ) 1,
    ∃ d : Scheme Bool Erased M 2, regular (bec δ) d ∧
      error (bec δ) d = 0 ∧ mean (bec δ) d ≤ ell M / (1-δ)

/-- Reweight the zero-error branch by q and add one immediate guess. -/
def guessMixture : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ δ ∈ Set.Ico (0 : ℝ) 1, ∀ d : Scheme Bool Erased M 2,
    regular (bec δ) d → error (bec δ) d = 0 → ∀ q ∈ Set.Icc (0 : ℝ) 1,
    ∃ c : Code Bool Erased M, regular (bec δ) c ∧
      error (bec δ) c = (1-q) * (1 - 1 / (M : ℝ)) ∧ mean (bec δ) c = q * mean (bec δ) d
end VLF.BEC
