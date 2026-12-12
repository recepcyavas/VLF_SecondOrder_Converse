module

public import VLFProof.PathLawProofs
public import VLFProof.Early
public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-! Definition 1 on arbitrary paths. An infinite stopping time has no terminal decision. -/
@[expose] public noncomputable section
open InfoTheory MeasureTheory
open scoped Classical ENNReal
namespace VLF
variable {X Y : Type} {M S : ℕ}

theorem hitTime_eq_iff {d : Scheme X Y M S} {w : Path Y M S} {n : ℕ} :
    hitTime d w = (n : ℕ∞) ↔ reaches d w n := by
  by_cases h : stops d w
  · rw [hitTime,dite_eq_left h,ENat.natCast_inj]
    exact ⟨fun he => he ▸ Nat.find_spec h,fun hn => reaches_unique (Nat.find_spec h) hn⟩
  · rw [hitTime,dite_eq_right h]
    exact iff_of_false (by simp) (fun hn => h ⟨n,hn⟩)

theorem hitTime_eq_top_iff {d : Scheme X Y M S} {w : Path Y M S} :
    hitTime d w = ⊤ ↔ ¬ stops d w := by
  unfold hitTime
  split <;> simp_all

theorem decision_eq_none_iff {d : Scheme X Y M S} {w : Path Y M S} :
    decision d w = none ↔ hitTime d w = ⊤ := by
  rw [hitTime_eq_top_iff]
  unfold decision
  split <;> simp_all

theorem decision_of_reaches {d : Scheme X Y M S} {w : Path Y M S} {n : ℕ}
    (hn : reaches d w n) :
    decision d w = some (d.dec n w.1.1 (cylinder n w).2) := by
  have h : stops d w := ⟨n,hn⟩
  rw [decision,dite_eq_left h,reaches_unique (Nat.find_spec h) hn]

theorem hitTime_le_iff {d : Scheme X Y M S} {w : Path Y M S} (n : ℕ) :
    hitTime d w ≤ (n:ℕ∞) ↔ ∃ k ≤ n, reaches d w k := by
  constructor
  · intro hn
    by_cases hs : stops d w
    · obtain ⟨k,hk⟩ := hs
      rw [hitTime_eq_iff.mpr hk] at hn
      exact ⟨k,by exact_mod_cast hn,hk⟩
    · rw [hitTime_eq_top_iff.mpr hs] at hn
      simp at hn
  · rintro ⟨k,hk,h⟩
    rw [hitTime_eq_iff.mpr h]
    exact_mod_cast hk

/-- This identification is pointwise under every law, including the auxiliary law in Appendix E. -/
theorem hit_iff_extended {d : Code X Y M} (w : Path Y M 3) (n : ℕ) :
    Early.hit d (cylinder n w) ↔
    hitTime d w ≤ (n : ℕ∞) ∧ decision d w = some w.1.2 := by
  rw [hitTime_le_iff]
  constructor
  · rintro ⟨k,hk,hfirst,hdec⟩
    have h : reaches d w k := hfirst
    exact ⟨⟨k,hk,h⟩,(decision_of_reaches h).trans (congrArg some hdec)⟩
  · rintro ⟨⟨k,hk,h⟩,he⟩
    rw [decision_of_reaches h] at he
    exact ⟨k,hk,h,Option.some.inj he⟩

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

def decoderPrefix (n : ℕ) (w : Path Y M S) : Fin S × Hist Y n := (w.1.1,(cylinder n w).2)

omit [Fintype Y] in
theorem decoderPrefix_measurable (n : ℕ) :
    Measurable (decoderPrefix (Y := Y) (M := M) (S := S) n) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp (cylinder_measurable n))

def decoderFiltration (Y : Type) [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (M S : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Path Y M S)) where
  seq n := MeasurableSpace.comap (decoderPrefix n) inferInstance
  mono' := by
    intro k n hkn s hs
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    let f : Fin S × Hist Y n → Fin S × Hist Y k := fun v => (v.1,take hkn v.2)
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨f ⁻¹' B,hB.preimage (measurable_of_countable f),rfl⟩
  le' n := measurable_iff_comap_le.mp (decoderPrefix_measurable n)

theorem hitTime_slice (d : Scheme X Y M S) (n : ℕ) :
    MeasurableSet[decoderFiltration Y M S n] {w | hitTime d w = (n:ℕ∞)} := by
  let A := {v : Fin S × Hist Y n | first d n v.1 v.2}
  refine MeasurableSpace.measurableSet_comap.mpr ⟨A,(Set.to_countable _).measurableSet,?_⟩
  ext w
  exact hitTime_eq_iff.symm

theorem hitTime_stopping (d : Scheme X Y M S) :
    IsStoppingTime (decoderFiltration Y M S) (hitTime d) :=
  isStoppingTime_of_measurableSet_eq (hitTime_slice d)

theorem hitTime_measurable (d : Scheme X Y M S) : Measurable (hitTime d) :=
  ENat.measurable_iff.mpr fun n => (decoderFiltration Y M S).le n _ (hitTime_slice d n)

theorem decision_measurable (d : Scheme X Y M S)
    [MeasurableSpace (Option (Fin M))] : Measurable (decision d) := by
  apply measurable_to_countable'
  intro z
  cases z with
  | none =>
    have h : decision d ⁻¹' {none} = hitTime d ⁻¹' {⊤} :=
      Set.ext fun _ => decision_eq_none_iff
    rw [h]
    exact (hitTime_measurable d) (measurableSet_singleton _)
  | some i =>
    let A := fun n => {v : Fin S × Hist Y n | d.dec n v.1 v.2 = i}
    have h : decision d ⁻¹' {some i} =
        ⋃ n : ℕ, (hitTime d ⁻¹' {(n:ℕ∞)}) ∩ (decoderPrefix n ⁻¹' A n) := by
      ext w
      change decision d w = some i ↔ _
      rw [Set.mem_iUnion]
      constructor
      · intro hw
        have hs : stops d w := by
          by_contra hn
          have := decision_eq_none_iff.mpr (hitTime_eq_top_iff.mpr hn)
          rw [hw] at this
          contradiction
        obtain ⟨n,hn⟩ := hs
        rw [decision_of_reaches hn] at hw
        exact ⟨n,hitTime_eq_iff.mpr hn,Option.some.inj hw⟩
      · rintro ⟨n,ht,hdec⟩
        exact (decision_of_reaches (hitTime_eq_iff.mp ht)).trans (congrArg some hdec)
    rw [h]
    exact MeasurableSet.iUnion fun n => ((hitTime_measurable d)
      (measurableSet_singleton _)).inter ((decoderPrefix_measurable n) (Set.to_countable _).measurableSet)

def extendedMean (d : Scheme X Y M S) (μ : Measure (Path Y M S)) : ℝ≥0∞ :=
  ∫⁻ w, (hitTime d w : ℝ≥0∞) ∂μ

theorem finite_mean_stops {d : Scheme X Y M S} {μ : Measure (Path Y M S)}
    (h : extendedMean d μ ≠ ∞) : ∀ᵐ w ∂μ, stops d w := by
  have hm : Measurable (fun w => (hitTime d w : ℝ≥0∞)) :=
    (measurable_of_countable ENat.toENNReal).comp (hitTime_measurable d)
  filter_upwards [ae_lt_top hm h] with w hw
  exact by_contra fun hn => hw.ne (by rw [hitTime_eq_top_iff.mpr hn,ENat.toENNReal_top])

/-- The extended expectation alone detects a failure to terminate or a divergent mean. -/
theorem regular_iff_extendedMean {W : X → Y → ℝ} {d : Scheme X Y M S}
    (hw : dmc W) (hM : 0 < M) (hseed : IsPMF d.seed)
    {μ : Measure (Path Y M S)} (hμ : physical W d μ) :
    regular W d ↔ extendedMean d μ ≠ ∞ := by
  have hL := finiteTerminalLaw_proof W inferInstance hw M S d hM hseed μ hμ
  constructor
  · intro hd
    obtain ⟨hs,hi⟩ := hL.2.1.mp hd
    have heq : extendedMean d μ = ENNReal.ofReal (∫ w, (timeIndex d w : ℝ) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun w => Nat.cast_nonneg _))]
      apply lintegral_congr_ae
      filter_upwards [hs] with w hw
      obtain ⟨n,hn⟩ := hw
      rw [hitTime_eq_iff.mpr hn,timeIndex_eq_of_reaches hn,ENNReal.ofReal_natCast,ENat.toENNReal_coe]
    rw [heq]
    exact ENNReal.ofReal_ne_top
  · intro hf
    have hs := finite_mean_stops hf
    have hm : Measurable (fun w => (hitTime d w : ℝ≥0∞)) :=
      (measurable_of_countable ENat.toENNReal).comp (hitTime_measurable d)
    refine hL.2.1.mpr ⟨hs,(integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf).congr ?_⟩
    filter_upwards [hs] with w hw
    obtain ⟨n,hn⟩ := hw
    rw [hitTime_eq_iff.mpr hn,timeIndex_eq_of_reaches hn,ENat.toENNReal_coe,ENNReal.toReal_natCast]

theorem extended_performance {W : X → Y → ℝ} {d : Scheme X Y M S}
    (hw : dmc W) (hd : regular W d) {μ : Measure (Path Y M S)} (hμ : physical W d μ) :
    extendedMean d μ = ENNReal.ofReal (mean W d) ∧
      μ.real {w | decision d w ≠ some w.1.2} = error W d := by
  have hL := finiteTerminalLaw_proof W inferInstance hw M S d hd.1 hd.2.1 μ hμ
  obtain ⟨hs,hi⟩ := hL.2.1.mp hd
  obtain ⟨ht,he⟩ := hL.2.2 hd
  constructor
  · rw [ht,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun w => Nat.cast_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards [hs] with w hw
    obtain ⟨n,hn⟩ := hw
    rw [hitTime_eq_iff.mpr hn,timeIndex_eq_of_reaches hn,ENNReal.ofReal_natCast,ENat.toENNReal_coe]
  · rw [he,Measure.real_def,Measure.real_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hs] with w hw
    obtain ⟨n,hn⟩ := hw
    rw [decision_of_reaches hn,decisionAtIndex,timeIndex_eq_of_reaches hn]
    simp

/-- Definition 1 expressed with extended time, including its value on every
nonstopping path, with a finite terminal message precisely when a halt occurs. -/
def terminalLaw (W : X → Y → ℝ) : Prop :=
  dmc W → ∀ (M S : ℕ) (d : Scheme X Y M S), 0 < M → IsPMF d.seed →
    ∀ μ : Measure (Path Y M S), physical W d μ →
      IsStoppingTime (decoderFiltration Y M S) (hitTime d) ∧
      Measurable (hitTime d) ∧
      (∀ w, hitTime d w = ⊤ ↔ ¬ stops d w) ∧
      (∀ w, decision d w = none ↔ hitTime d w = ⊤) ∧
      (∀ a, μ.real (terminalFiber d a) = mass W d a) ∧
      (regular W d ↔ extendedMean d μ ≠ ∞) ∧
      (regular W d → (∀ᵐ w ∂μ, stops d w) ∧
        extendedMean d μ = ENNReal.ofReal (mean W d) ∧
        μ.real {w | decision d w ≠ some w.1.2} = error W d)

theorem terminalLaw_proof (W : X → Y → ℝ) : terminalLaw W := by
  intro hw M S d hm hseed μ hμ
  exact ⟨hitTime_stopping d,hitTime_measurable d,fun _ => hitTime_eq_top_iff,
    fun _ => decision_eq_none_iff,terminalFiber_measure_real hμ,regular_iff_extendedMean hw hm hseed hμ,
    fun hd => ⟨(hasSum_mass_iff_ae_stops hμ).mp hd.2.2.1,extended_performance hw hd hμ⟩⟩

end VLF
