module

public import VLFProof.TerminalLawProofs
public import InfoTheoryLib.Network.FeedbackLaw
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public noncomputable section
open InfoTheory MeasureTheory Finset Preorder
open scoped Classical ENNReal
namespace VLF

/-- A finite real probability mass function as a measure. -/
def finiteLaw {A : Type} [Fintype A] [MeasurableSpace A] (p : A → ℝ)
    (hp : IsPMF p) : Measure A :=
  (PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.nonneg a), hp.sum_eq_one, ENNReal.ofReal_one])).toMeasure

instance finiteLaw_probability {A : Type} [Fintype A] [MeasurableSpace A]
    (p : A → ℝ) (hp : IsPMF p) : IsProbabilityMeasure (finiteLaw p hp) := by
  unfold finiteLaw
  infer_instance

theorem finiteLaw_apply_singleton {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : A → ℝ} (hp : IsPMF p) (a : A) :
    finiteLaw p hp {a} = ENNReal.ofReal (p a) := by
  simp [finiteLaw]

theorem finiteLaw_map {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    {p : A → ℝ} (hp : IsPMF p) (f : A → B) :
    (finiteLaw p hp).map f = finiteLaw (dist p f) (hp.dist f) := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton _),
    finiteLaw_apply_singleton]
  unfold finiteLaw
  rw [PMF.toMeasure_apply_fintype]
  unfold InfoTheory.dist
  rw [ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : f a = b <;> simp [Set.indicator,ha,PMF.ofFintype_apply]
  · intro a _
    split <;> simp [hp.nonneg]

section Coordinates

variable {Z Y : Type} [Fintype Z] [Fintype Y] [MeasurableSpace Z] [MeasurableSpace Y]
  [MeasurableSingletonClass Z] [MeasurableSingletonClass Y]

private def Coord (Z Y : Type) : ℕ → Type
  | 0 => Z
  | _+1 => Y

private instance (n : ℕ) : Fintype (Coord Z Y n) := by cases n <;> dsimp [Coord] <;> infer_instance
private instance (n : ℕ) : MeasurableSpace (Coord Z Y n) := by cases n <;> dsimp [Coord] <;> infer_instance
private instance (n : ℕ) : MeasurableSingletonClass (Coord Z Y n) := by
  cases n <;> dsimp [Coord] <;> infer_instance
private instance (n : ℕ) : TopologicalSpace (Coord Z Y n) := ⊥
private instance (n : ℕ) : DiscreteTopology (Coord Z Y n) := ⟨rfl⟩
private instance (n : ℕ) : BorelSpace (Coord Z Y n) := by
  refine ⟨?_⟩
  rw [borel_eq_top_of_discrete]
  exact eq_top_iff.mpr (fun s _ => (Set.to_countable s).measurableSet)

private def gather (x : ∀ n, Coord Z Y n) : Z × (ℕ → Y) := (x 0,fun i => x (i+1))

omit [Fintype Z] [Fintype Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass Y] in
private theorem gather_measurable : Measurable (gather (Z := Z) (Y := Y)) :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i => measurable_pi_apply (i+1))

private def splitPrefix (n : ℕ) (z : (i : Iic n) → Coord Z Y i.val) : Z × Hist Y n :=
  (z ⟨0,Finset.mem_Iic.mpr (Nat.zero_le n)⟩,
    fun i => z ⟨i.val + 1,Finset.mem_Iic.mpr i.isLt⟩)

private def joinPrefix (n : ℕ) (z : Z × Hist Y n) :
    (i : Iic n) → Coord Z Y i.val
  | ⟨0,_⟩ => z.1
  | ⟨k+1,h⟩ => z.2 ⟨k,Finset.mem_Iic.mp h⟩

omit [Fintype Z] [Fintype Y] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass Y] in
private theorem prefix_roundtrip (n : ℕ) (z : Z × Hist Y n) :
    splitPrefix n (joinPrefix n z) = z := rfl

omit [Fintype Z] [Fintype Y] [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSingletonClass Z] [MeasurableSingletonClass Y] in
private theorem prefix_compatible {a b : ℕ} (hab : a ≤ b) :
    frestrictLe₂ hab ∘ joinPrefix (Z := Z) (Y := Y) b =
      joinPrefix a ∘ (fun z : Z × Hist Y b => (z.1,take hab z.2)) := by
  funext z i
  rcases i with ⟨i,hi⟩
  cases i <;> rfl

end Coordinates

variable {X Y : Type} [Fintype Y] [MeasurableSpace Y]

theorem pathExistence_proof (W : X → Y → ℝ) : pathExistence W := by
  intro hms hw M S d hM hseed
  let : MeasurableSingletonClass Y := hms
  let Z := Fin S × Fin M
  let μ (n : ℕ) := finiteLaw (fbLaw (prior d) W d.enc n)
    (fbLaw_isPMF (prior_isPMF hM hseed) hw.2.2 n)
  let P (n : ℕ) := (μ n).map (joinPrefix (Z := Z) (Y := Y) n)
  have (n : ℕ) : IsProbabilityMeasure (μ n) := finiteLaw_probability _ _
  have (n : ℕ) : IsProbabilityMeasure (P n) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have hprojective : IsProjectiveMeasureFamily (inducedFamily P) := by
    apply isProjectiveMeasureFamily_inducedFamily
    intro a b hab
    unfold P
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _), prefix_compatible,
      ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    unfold μ
    rw [finiteLaw_map]
    congr 1
    exact dist_fbLaw_prefix hw.2.2 a b hab
  let Q := projectiveLimit (inducedFamily P) hprojective
  have : IsProbabilityMeasure Q := isProbabilityMeasure_projectiveLimit hprojective
  let ν := Q.map (gather (Z := Z) (Y := Y))
  refine ⟨ν, (Measure.isProbabilityMeasure_map_iff gather_measurable.aemeasurable).2 inferInstance, ?_⟩
  intro n z
  have hP : Q.map (frestrictLe n) = P n := by
    have hp := (isProjectiveLimit_projectiveLimit hprojective) (Iic n)
    exact hp.trans (inducedFamily_Iic P n)
  have hmap : ν.map (cylinder n) = μ n := by
    unfold ν
    rw [Measure.map_map (cylinder_measurable n) gather_measurable]
    change Q.map (splitPrefix n ∘ frestrictLe n) = μ n
    rw [← Measure.map_map (measurable_of_countable _) (by fun_prop), hP]
    unfold P
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hid : splitPrefix (Z := Z) (Y := Y) n ∘ joinPrefix n = id :=
      funext (prefix_roundtrip n)
    rw [hid, Measure.map_id]
  have h : ν {w | cylinder n w = z} = μ n {z} := by
    rw [← hmap, Measure.map_apply (cylinder_measurable n) (measurableSet_singleton z)]
    rfl
  change (ν {w | cylinder n w = z}).toReal = _
  rw [h]
  unfold μ
  rw [finiteLaw_apply_singleton, ENNReal.toReal_ofReal]
  exact (fbLaw_isPMF (prior_isPMF hM hseed) hw.2.2 n).nonneg _


theorem physical_prefix_map {M S : ℕ} [MeasurableSingletonClass Y] {W : X → Y → ℝ}
    {d : Scheme X Y M S} {μ : Measure (Path Y M S)} (hw : IsChannel W)
    (hM : 0 < M) (hseed : IsPMF d.seed) (hμ : physical W d μ) (n : ℕ) :
    μ.map (cylinder n) = finiteLaw (fbLaw (prior d) W d.enc n)
      (fbLaw_isPMF (prior_isPMF hM hseed) hw n) := by
  let := hμ.1
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (cylinder_measurable n) (measurableSet_singleton _), finiteLaw_apply_singleton]
  change μ {w | cylinder n w = a} = _
  rw [← hμ.2 n a, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem integrable_finite_domain {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsFiniteMeasure ν] (f : A → ℝ) :
    Integrable f ν := by
  refine Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ a, ‖f a‖) (ae_of_all _ fun a => ?_)
  exact Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ a)

theorem physical_prefix_integral {M S : ℕ} [MeasurableSingletonClass Y] {W : X → Y → ℝ}
    {d : Scheme X Y M S} {μ : Measure (Path Y M S)} (hw : IsChannel W)
    (hM : 0 < M) (hseed : IsPMF d.seed) (hμ : physical W d μ) (n : ℕ)
    (f : (Fin S × Fin M) × Hist Y n → ℝ) :
    (∫ w, f (cylinder n w) ∂μ) = ∑ a, fbLaw (prior d) W d.enc n a * f a := by
  let := hμ.1
  rw [← integral_map (cylinder_measurable n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,
    physical_prefix_map hw hM hseed hμ]
  rw [integral_fintype (integrable_finite_domain _ f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.real_def, finiteLaw_apply_singleton,
    ENNReal.toReal_ofReal ((fbLaw_isPMF (prior_isPMF hM hseed) hw n).nonneg _), smul_eq_mul]


theorem finiteLaw_integral {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : A → ℝ} (hp : IsPMF p) (f : A → ℝ) :
    (∫ a, f a ∂finiteLaw p hp) = ∑ a, p a * f a := by
  rw [integral_fintype (integrable_finite_domain _ f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.real_def,finiteLaw_apply_singleton,ENNReal.toReal_ofReal (hp.nonneg _),smul_eq_mul]

theorem finiteLaw_ae_support {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : A → ℝ} (hp : IsPMF p) :
    ∀ᵐ a ∂finiteLaw p hp, 0 < p a := by
  rw [ae_iff]
  unfold finiteLaw
  rw [PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : 0 < p a
  · simp [Set.indicator]
  · have hz : p a = 0 := le_antisymm (le_of_not_gt ha) (hp.nonneg a)
    simp [Set.indicator,hz]

end VLF
