module

public import VLFProof.CodeEquivalenceProofs
public import VLFProof.ExtendedStoppingProofs
public import VLFProof.FanoProofs

/-! Definition 1, (19)–(21), with actual sample spaces on both sides.
The first-halt and terminal-message identities are pointwise on the original samples. -/
@[expose] public noncomputable section
open MeasureTheory InfoTheory
open scoped ENNReal Classical
namespace VLF.DefinitionOne

variable {X Y Ω : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Ω] {M : ℕ} {μ : Measure Ω} {z : Ω → Path Y M 3}
  {T : Ω → ℕ} {W : X → Y → ℝ} {d : Code X Y M} {N e : ℝ}

omit [Fintype Y] [MeasurableSingletonClass Y] in
/-- The stopping witness fixes both the extended first hit and the partial decoder. -/
theorem Corresponds.extended (h : Corresponds W d μ z T) (w : Ω) :
    hitTime d (z w) = (T w : ℕ∞) ∧ decision d (z w) = some (guess (maps d) z T w) := by
  have hr := (h.reachesIff w (T w)).mp rfl
  exact ⟨hitTime_eq_iff.mpr hr,decision_of_reaches hr⟩

/-- The original message-set optimization over arbitrary probability spaces. -/
def manuscriptSizes (W : X → Y → ℝ) (N e : ℝ) : Set ℕ :=
  {m | ∃ (a : Maps X Y m) (Ω : Type) (_ : MeasurableSpace Ω)
         (μ : Measure Ω) (z : Ω → Path Y m 3) (T : Ω → ℕ), Manuscript W a N e μ z T}

theorem sizes_eq_manuscript (hw : dmc W) (N e : ℝ) :
    sizes W N e = manuscriptSizes W N e := by
  ext m
  exact admissible_iff hw

theorem manuscript_maximum [Fintype X] (hw : dmc W) (hN : 0 < N)
    (he : e ∈ Set.Ico (0:ℝ) 1) : IsGreatest (manuscriptSizes W N e) (mStar W N e) := by
  rw [← sizes_eq_manuscript hw]
  exact operationalMaximum_proof W hw N e hN he

/-- Extended-mean budget and error are equivalent to the original terminal sums.
This test also applies to proposed schemes with positive nontermination probability. -/
theorem valid_iff_path_budgets (hw : dmc W) (hM : 0 < M) (hseed : IsPMF d.seed)
    {ν : Measure (Path Y M 3)} (hν : physical W d ν) (hN : 0 < N)
    (he : e ∈ Set.Icc (0:ℝ) 1) :
    valid W d N e ↔ extendedMean d ν ≤ ENNReal.ofReal N ∧
      ν.real {w | decision d w ≠ some w.1.2} ≤ e := by
  constructor
  · intro hd
    obtain ⟨ht,herr⟩ := extended_performance hw hd.2.2.1 hν
    rw [ht,herr]
    exact ⟨ENNReal.ofReal_le_ofReal hd.2.2.2.1,hd.2.2.2.2⟩
  · rintro ⟨ht,herr⟩
    have hreg := (regular_iff_extendedMean hw hM hseed hν).mpr
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
    obtain ⟨hmean,herror⟩ := extended_performance hw hreg hν
    rw [hmean] at ht
    rw [herror] at herr
    exact ⟨hN,he,hreg,(ENNReal.ofReal_le_ofReal_iff hN.le).mp ht,herr⟩

/-- The polar-risk posterior used by the converse is the original conditional law. -/
theorem original_terminal_test (hw : dmc W) {a : Maps X Y M} (h : Manuscript W a N e μ z T) :
    ∃ halt, let c := a.code halt
            valid W c N e ∧ Corresponds W c μ z T ∧
            ∀ w, hitTime c (z w) = (T w : ℕ∞) ∧ decision c (z w) = some (guess a z T w) := by
  obtain ⟨halt,hv,hc⟩ := canonicalize hw h
  exact ⟨halt,hv,hc,hc.extended⟩

end VLF.DefinitionOne
