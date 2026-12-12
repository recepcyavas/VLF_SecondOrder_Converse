module

public import VLFProof.PathLawProofs
public import VLFProof.PosteriorProofs

/-!
# Definition 1 on an arbitrary probability space

A sample gives the common seed, the uniform message and the whole output
sequence. Encoding and decoding maps are fixed before any stopping rule is
chosen. The physical hypothesis below is a conditional probability on every
positive atom of the finite full history. No cylinder law is assumed.
-/
@[expose] public noncomputable section
open MeasureTheory InfoTheory
open scoped Classical ENNReal
namespace VLF.DefinitionOne

variable {X Y Ω : Type} {M : ℕ}

/-- Seed labels of zero probability pad alphabets with fewer than three symbols. -/
structure Maps (X Y : Type) (M : ℕ) where
  seed : Fin 3 → ℝ
  enc : ∀ k, (Fin 3 × Fin M) → Hist Y k → X
  dec : ∀ k, Fin 3 → Hist Y k → Fin M

def Maps.code (a : Maps X Y M) (h : ∀ n, Fin 3 → Hist Y n → Prop) : Code X Y M :=
  ⟨a.seed,a.enc,h,a.dec⟩

def maps (d : Code X Y M) : Maps X Y M := ⟨d.seed,d.enc,d.dec⟩

def obs (z : Ω → Path Y M 3) (n : ℕ) (w : Ω) :=
  ((z w).1.1, (cylinder n (z w)).2)

def finalAtom (z : Ω → Path Y M 3) (T : Ω → ℕ) (w : Ω) : Atom Y M 3 :=
  ⟨T w,cylinder (T w) (z w)⟩

def guess (a : Maps X Y M) (z : Ω → Path Y M 3) (T : Ω → ℕ) (w : Ω) :=
  a.dec (T w) (z w).1.1 (cylinder (T w) (z w)).2

variable [MeasurableSpace Ω] [MeasurableSpace Y]

/-- The finite alphabet conditional law of the next output given (U,W,Y^n). -/
def causal (W : X → Y → ℝ) (a : Maps X Y M) (μ : Measure Ω) (z : Ω → Path Y M 3) : Prop :=
  ∀ n (v : Fin 3 × Fin M) (y : Hist Y n) (b : Y),
    0 < μ.real {w | cylinder n (z w) = (v,y)} →
      μ.real {w | cylinder n (z w) = (v,y) ∧ (z w).2 n = b} /
        μ.real {w | cylinder n (z w) = (v,y)} = W (a.enc n v y) b

/-- The first equation specifies both independence and the two marginals. -/
def sourceLaw (W : X → Y → ℝ) (a : Maps X Y M) (μ : Measure Ω)
    (z : Ω → Path Y M 3) : Prop :=
  (∀ v, μ.real {w | (z w).1 = v} = a.seed v.1 * (1 / (M : ℝ))) ∧ causal W a μ z

def stoppingTime (z : Ω → Path Y M 3) (T : Ω → ℕ) : Prop :=
  ∀ n, @MeasurableSet Ω (MeasurableSpace.comap (obs z n) inferInstance) {w | T w = n}

structure Manuscript (W : X → Y → ℝ) (a : Maps X Y M) (N e : ℝ)
    (μ : Measure Ω) (z : Ω → Path Y M 3) (T : Ω → ℕ) : Prop where
  positive : 0 < M
  budget : 0 < N
  tolerance : e ∈ Set.Icc (0 : ℝ) 1
  seedPMF : IsPMF a.seed
  probability : IsProbabilityMeasure μ
  measurable : Measurable z
  law : sourceLaw W a μ z
  stopping : stoppingTime z T
  finiteMean : Integrable (fun w => (T w : ℝ)) μ
  meanBound : (∫ w, (T w : ℝ) ∂μ) ≤ N
  errorBound : μ.real {w | guess a z T w ≠ (z w).1.2} ≤ e

variable [Fintype Y] [MeasurableSingletonClass Y]
variable {μ : Measure Ω} {z : Ω → Path Y M 3} {T : Ω → ℕ}
variable {W : X → Y → ℝ} {d : Code X Y M}

omit [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y] in
private theorem successorEvent (z : Ω → Path Y M 3) (n : ℕ)
    (v : Fin 3 × Fin M) (y : Hist Y n) (b : Y) :
    {w | cylinder (n+1) (z w) = (v,Fin.snoc y b)} =
    {w | cylinder n (z w) = (v,y) ∧ (z w).2 n = b} := by
  ext w
  constructor
  · intro hw
    have hv := congrArg Prod.fst hw
    have h : (cylinder (n+1) (z w)).2 = Fin.snoc y b := congrArg Prod.snd hw
    have hi := congrArg Fin.init h
    rw [Fin.init_snoc] at hi
    have hl := congrFun h (Fin.last n)
    rw [Fin.snoc_last] at hl
    exact ⟨Prod.ext hv hi,hl⟩
  · rintro ⟨hw,hb⟩
    have hv := congrArg Prod.fst hw
    refine Prod.ext hv ?_
    change (cylinder (n+1) (z w)).2 = Fin.snoc y b
    have hi : Fin.init (cylinder (n+1) (z w)).2 = y := congrArg Prod.snd hw
    have hl : (cylinder (n+1) (z w)).2 (Fin.last n) = b := hb
    rw [← hi,← hl,Fin.snoc_init_self]

omit [Fintype Y] in
private theorem prefix_probability (hz : Measurable z) (n : ℕ)
    (v : (Fin 3 × Fin M) × Hist Y n) :
    (μ.map z).real {x | cylinder n x = v} = μ.real {w | cylinder n (z w) = v} :=
  map_measureReal_apply hz ((measurableSet_singleton v).preimage (cylinder_measurable n))

omit [Fintype Y] in
/-- Chain rule, including extension of zero-probability prefixes. -/
theorem sourceLaw_iff_physical (hμ : IsProbabilityMeasure μ) (hz : Measurable z)
    (W : X → Y → ℝ) (d : Code X Y M) :
    sourceLaw W (maps d) μ z ↔ physical W d (μ.map z) := by
  have zero (v : Fin 3 × Fin M) (y : Hist Y 0) :
      {w | cylinder 0 (z w) = (v,y)} = {w | (z w).1 = v} := by
    ext w
    exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (Subsingleton.elim _ _)⟩
  have hprior (v : Fin 3 × Fin M) :
      prior d v = (maps d).seed v.1 * (1 / (M:ℝ)) := by
    simp [prior,prodDist,uniformPMF,maps]
  constructor
  · rintro ⟨hseed,hstep⟩
    refine ⟨(Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 hμ,?_⟩
    intro n q
    rw [prefix_probability hz]
    induction n with
    | zero =>
      obtain ⟨v,y⟩ := q
      rw [zero, hseed, fbLaw, hprior]
    | succ n ih =>
      obtain ⟨v,y'⟩ := q
      obtain ⟨y,b,rfl⟩ : ∃ y : Hist Y n, ∃ b, y' = Fin.snoc y b :=
        ⟨Fin.init y', y' (Fin.last n), (Fin.snoc_init_self y').symm⟩
      rw [successorEvent,fbLaw_snoc,← ih (v,y)]
      rcases (measureReal_nonneg (μ := μ) (s := {w | cylinder n (z w) = (v,y)})).eq_or_lt with hp|hp
      · have hle := measureReal_mono (μ := μ)
          (show {w | cylinder n (z w) = (v,y) ∧ (z w).2 n = b} ⊆
            {w | cylinder n (z w) = (v,y)} from fun _ h => h.1)
        rw [← hp,zero_mul]
        exact le_antisymm (hle.trans_eq hp.symm) measureReal_nonneg
      · exact ((div_eq_iff hp.ne').mp (hstep n v y b hp)).trans (mul_comm _ _)
  · intro hphys
    have law (n : ℕ) (q : (Fin 3 × Fin M) × Hist Y n) :
        μ.real {w | cylinder n (z w) = q} = fbLaw (prior d) W d.enc n q :=
      (prefix_probability hz n q).symm.trans (hphys.2 n q)
    constructor
    · intro v
      rw [← zero v Fin.elim0,law,fbLaw,hprior]
    · intro n v y b hp
      apply (div_eq_iff hp.ne').mpr
      rw [← successorEvent,law,fbLaw_snoc,law,mul_comm]
      rfl

omit [MeasurableSpace Ω] in
/-- Stopping indicators represent the first halt pointwise on the given space. -/
theorem choose_halts {a : Maps X Y M} (h : stoppingTime z T) :
    ∃ halt, ∀ w n, T w = n ↔ reaches (a.code halt) (z w) n := by
  obtain ⟨halt,hh⟩ := historyRepresentation_proof (Y := Y) inferInstance Ω
    (fun w => (z w).1.1) (fun w => (z w).2) T h
  refine ⟨halt,fun w n => ⟨fun hn => ⟨(hh w n).mp hn,?_⟩,fun hr => (hh w n).mpr hr.1⟩⟩
  intro i hi
  have he : T w = i.val := (hh w i.val).mpr hi
  exact i.isLt.ne (he.symm.trans hn)

omit [MeasurableSpace Ω] in
theorem stopping_of_reaches (hr : ∀ w n, T w = n ↔ reaches d (z w) n) :
    stoppingTime z T := by
  intro n
  let B : Set (Fin 3 × Hist Y n) := {q | first d n q.1 q.2}
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨B, (Set.to_countable B).measurableSet, Set.ext fun w => (hr w n).symm⟩


/-- All paths from the actual sample space stop, even though some canonical paths
may never stop. The nonstopping paths carry no probability under the pushforward. -/
private theorem stops_measurable (d : Code X Y M) :
    MeasurableSet {x | stops d x} := by
  rw [← iUnion_terminalFiber]
  exact MeasurableSet.iUnion (terminalFiber_measurable d)

theorem ae_stop (hz : Measurable z) (hr : ∀ w n, T w = n ↔ reaches d (z w) n) :
    ∀ᵐ x ∂μ.map z, stops d x :=
  (ae_map_iff hz.aemeasurable (stops_measurable d)).mpr
    (ae_of_all _ (fun w => ⟨T w,(hr w _).mp rfl⟩))

/-- A statistic on stopped histories, extended by zero off the stopping event. -/
private def payoff (d : Code X Y M) (g : Atom Y M 3 → ℝ) (x : Path Y M 3) :=
  if stops d x then g ⟨timeIndex d x,cylinder (timeIndex d x) x⟩ else 0

omit [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] in
private theorem payoff_on (d : Code X Y M) (g : Atom Y M 3 → ℝ)
    (a : Atom Y M 3) (x : Path Y M 3) (hx : x ∈ terminalFiber d a) : payoff d g x = g a := by
  have hs : stops d x := ⟨a.1,hx.1⟩
  rw [payoff,ite_eq_left hs,timeIndex_eq_of_reaches hx.1,hx.2]

private theorem payoff_measurable (d : Code X Y M) (g : Atom Y M 3 → ℝ) :
    Measurable (payoff d g) := by
  intro B _
  have h : payoff d g ⁻¹' B =
      (if 0 ∈ B then {x | stops d x}ᶜ else ∅) ∪
        ⋃ a, if g a ∈ B then terminalFiber d a else ∅ := by
    ext x
    constructor
    · intro hx
      by_cases hs : stops d x
      · obtain ⟨n,hn⟩ := hs
        let a : Atom Y M 3 := ⟨n,cylinder n x⟩
        have ha : x ∈ terminalFiber d a := ⟨hn,rfl⟩
        have hb : g a ∈ B := (payoff_on d g a x ha) ▸ (show payoff d g x ∈ B from hx)
        exact Or.inr (Set.mem_iUnion.mpr ⟨a,by rw [ite_eq_left hb]; exact ha⟩)
      · have hb : 0 ∈ B := by simpa [payoff,hs] using hx
        exact Or.inl (by rw [ite_eq_left hb]; exact hs)
    · rintro (hx|hx)
      · split at hx
        · rename_i hb
          have hs : ¬stops d x := hx
          simpa [payoff,hs] using hb
        · contradiction
      · obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
        split at ha
        · rename_i hb
          change payoff d g x ∈ B
          rwa [payoff_on d g a x ha]
        · contradiction
  rw [h]
  apply MeasurableSet.union
  · split
    · exact (stops_measurable d).compl
    · exact MeasurableSet.empty
  · apply MeasurableSet.iUnion
    intro a
    split
    · exact terminalFiber_measurable d a
    · exact MeasurableSet.empty

/-- Transport of every integrable statistic, including time, error, the MAP
decision and all the pre-use stopped sums, on the original sample space. -/
theorem transfer (hz : Measurable z) (hr : ∀ w n, T w = n ↔ reaches d (z w) n)
    (hphys : physical W d (μ.map z)) (g : Atom Y M 3 → ℝ) :
    (Integrable (fun w => g (finalAtom z T w)) μ ↔
      Summable (fun a => mass W d a * |g a|)) ∧
    (Integrable (fun w => g (finalAtom z T w)) μ →
      (∫ w, g (finalAtom z T w) ∂μ) = avg W d g) := by
  have hf := payoff_measurable d g
  have hs := ae_stop (μ := μ) hz hr
  have ht := transfer_terminal_integral hphys hs (payoff_on d g)
  have he : (payoff d g ∘ z) = (fun w => g (finalAtom z T w)) :=
    funext fun w => payoff_on d g _ (z w) ⟨(hr w _).mp rfl,rfl⟩
  have hiff := integrable_map_measure (μ := μ) hf.aestronglyMeasurable hz.aemeasurable
  rw [he] at hiff
  refine ⟨hiff.symm.trans ht.1,fun hi => ?_⟩
  have h := ht.2 (hiff.mpr hi)
  rw [integral_map hz.aemeasurable hf.aestronglyMeasurable] at h
  simpa only [← he,Function.comp_def] using h

/-- In particular the pushforward gives the exact mass of each terminal atom. -/
theorem terminal_probability (hz : Measurable z) (hr : ∀ w n, T w = n ↔ reaches d (z w) n)
    (hphys : physical W d (μ.map z)) (a : Atom Y M 3) :
    μ.real {w | finalAtom z T w = a} = mass W d a := by
  rw [← terminalFiber_measure_real hphys a, map_measureReal_apply hz (terminalFiber_measurable d a)]
  congr 1
  ext w
  change (finalAtom z T w = a) ↔ (reaches d (z w) a.1 ∧ cylinder a.1 (z w) = a.2)
  constructor
  · rintro rfl
    exact ⟨(hr w _).mp rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    rw [finalAtom,(hr w _).mpr h₁,h₂]

theorem regular_iff_integrable (hz : Measurable z)
    (hr : ∀ w n, T w = n ↔ reaches d (z w) n)
    (hphys : physical W d (μ.map z)) (hm : 0 < M) (hseed : IsPMF d.seed) :
    regular W d ↔ Integrable (fun w => (T w : ℝ)) μ := by
  have hs := (hasSum_mass_iff_ae_stops hphys).mpr (ae_stop hz hr)
  have ht := (transfer hz hr hphys (fun a => (τ a : ℝ))).1
  have absτ (a : Atom Y M 3) : |(τ a : ℝ)| = (τ a : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  simp only [absτ] at ht
  exact ⟨fun hd => ht.mpr hd.2.2.2, fun hi => ⟨hm,hseed,hs,ht.mp hi⟩⟩

theorem event_probability (hz : Measurable z) (hr : ∀ w n, T w = n ↔ reaches d (z w) n)
    (hphys : physical W d (μ.map z)) (hμ : IsProbabilityMeasure μ)
    (P : Atom Y M 3 → Prop) :
    μ.real {w | P (finalAtom z T w)} = prob W d P := by
  let E := {w | P (finalAtom z T w)}
  let g := fun a : Atom Y M 3 => flag (P a)
  have hm : Measurable (fun w => g (finalAtom z T w)) := by
    have he : (payoff d g ∘ z) = (fun w => g (finalAtom z T w)) :=
      funext fun w => payoff_on d g _ (z w) ⟨(hr w _).mp rfl,rfl⟩
    rw [← he]
    exact (payoff_measurable d g).comp hz
  have hE : MeasurableSet E := by
    have he : E = (fun w => g (finalAtom z T w)) ⁻¹' {1} := by
      ext w
      change P (finalAtom z T w) ↔ flag (P (finalAtom z T w)) = 1
      simp [flag]
    rw [he]
    exact (measurableSet_singleton _).preimage hm
  have he : (fun w => g (finalAtom z T w)) = E.indicator (fun _ => (1 : ℝ)) := by
    funext w
    change flag (w ∈ E) = _
    simp [flag,Set.indicator]
  have hi : Integrable (fun w => g (finalAtom z T w)) μ := by
    rw [he]
    exact (integrable_const _).indicator hE
  have heq := (transfer hz hr hphys g).2 hi
  rw [he,integral_indicator hE,integral_const,smul_eq_mul,mul_one,
    Measure.real_def,Measure.restrict_apply_univ] at heq
  exact heq


/-- Posterior on the arbitrary source space, with the uniform value at null histories. -/
def posteriorAt (μ : Measure Ω) (z : Ω → Path Y M 3) (n : ℕ)
    (u : Fin 3) (y : Hist Y n) (m : Fin M) : ℝ :=
  let q := μ.real {w | obs z n w = (u,y)}
  if q = 0 then 1 / (M : ℝ)
  else μ.real {w | obs z n w = (u,y) ∧ (z w).1.2 = m} / q

theorem posterior_eq (hμ : IsProbabilityMeasure μ) (hz : Measurable z)
    (hphys : physical W d (μ.map z)) (n : ℕ) (u : Fin 3) (y : Hist Y n) :
    posteriorAt μ z n u y = rho W d n u y := by
  let E := fun m : Fin M => {w | obs z n w = (u,y) ∧ (z w).1.2 = m}
  have hE (m : Fin M) : E m = {w | cylinder n (z w) = ((u,m),y)} := by
    ext w
    simp [E,obs,cylinder,Prod.ext_iff,and_assoc,and_comm]
  have he (m : Fin M) : μ.real (E m) =
      uniformPMF (Fin M) m * observation W d n m (u,y) := by
    rw [hE,← prefix_probability hz,hphys.2,joint_law_factor]
  have hd : Pairwise (fun m m' => Disjoint (E m) (E m')) := by
    intro m m' h
    exact Set.disjoint_left.mpr (fun w hw hw' => h (hw.2.symm.trans hw'.2))
  have hm (m : Fin M) : MeasurableSet (E m) := by
    rw [hE]
    exact (measurableSet_singleton _).preimage ((cylinder_measurable n).comp hz)
  have hu : {w | obs z n w = (u,y)} = ⋃ m, E m := by
    ext w
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨(z w).1.2,h,rfl⟩,
      fun h => by obtain ⟨_,hh⟩ := Set.mem_iUnion.mp h; exact hh.1⟩
  have hq : μ.real {w | obs z n w = (u,y)} =
      outDist (uniformPMF (Fin M)) (observation W d n) (u,y) := by
    rw [hu,measureReal_iUnion_fintype hd hm]
    exact Finset.sum_congr rfl fun m _ => he m
  funext m
  change (if μ.real {w | obs z n w = (u,y)} = 0 then 1 / (M : ℝ)
    else μ.real (E m) / μ.real {w | obs z n w = (u,y)}) = _
  rw [hq,he,rho,posterior]
  simp [uniformPMF]


/-- The conditional-probability test of Lemma 1 on the original space.
Its conditioning events are preimages of arbitrary padded-observation events. -/
theorem posterior_test (hw : dmc W) (hμ : IsProbabilityMeasure μ) (hz : Measurable z)
    (hr : ∀ w n, T w = n ↔ reaches d (z w) n)
    (hphys : physical W d (μ.map z)) (hd : regular W d)
    (m : Fin M) (B : Set (Atom Y M 3)) (hB : @MeasurableSet _ (observed Y M 3) B) :
    μ.real {w | (z w).1.2 = m ∧ finalAtom z T w ∈ B} =
      ∫ w, posteriorAt μ z (T w) (z w).1.1 (cylinder (T w) (z w)).2 m *
        flag (finalAtom z T w ∈ B) ∂μ := by
  let g := fun a : Atom Y M 3 => terminal W d a m * flag (a ∈ B)
  have hi : Integrable (fun w => g (finalAtom z T w)) μ := by
    apply (transfer hz hr hphys g).1.mpr
    apply integrable_of_bounded hw.2.2 hd (K := 1) (f := fun a => |g a|)
    intro a
    have h := rho_isPMF hw.2.2 hd a.1 (seedAt a) a.2.2
    have h0 : 0 ≤ terminal W d a m := h.nonneg _
    have h1 : terminal W d a m ≤ 1 := h.le_one _
    by_cases ha : a ∈ B <;> simp [g,flag,ha,abs_of_nonneg h0,h1]
  have hl := event_probability hz hr hphys hμ (fun a => msg a = m ∧ a ∈ B)
  have hpost := ((paddedPosterior_proof W inferInstance hw M d hd).2.2 m).2 B hB
  have he := (transfer hz hr hphys g).2 hi
  simp_rw [posterior_eq hμ hz hphys]
  exact hl.trans (hpost.trans he.symm)

/-- The same seed law, causal encoder and decoder operate on the same samples.
The first-halt identity is pointwise, including any null histories actually sampled. -/
structure Corresponds (W : X → Y → ℝ) (d : Code X Y M) (μ : Measure Ω)
    (z : Ω → Path Y M 3) (T : Ω → ℕ) : Prop where
  reachesIff : ∀ w n, T w = n ↔ reaches d (z w) n
  pathLaw : physical W d (μ.map z)
  atoms : ∀ a, μ.real {w | finalAtom z T w = a} = mass W d a
  events : ∀ P, μ.real {w | P (finalAtom z T w)} = prob W d P
  expectedTime : (∫ w, (T w : ℝ) ∂μ) = mean W d
  actualError : μ.real {w | guess (maps d) z T w ≠ (z w).1.2} = error W d
  finitePosterior : ∀ n u y, posteriorAt μ z n u y = rho W d n u y
  stoppedPosterior : ∀ w, posteriorAt μ z (T w) (z w).1.1 (cylinder (T w) (z w)).2 =
    terminal W d (finalAtom z T w)
  terminalTest : ∀ m : Fin M, ∀ B : Set (Atom Y M 3), @MeasurableSet _ (observed Y M 3) B →
    μ.real {w | (z w).1.2 = m ∧ finalAtom z T w ∈ B} =
      ∫ w, posteriorAt μ z (T w) (z w).1.1 (cylinder (T w) (z w)).2 m *
        flag (finalAtom z T w ∈ B) ∂μ

private theorem corresponds_of_physical (hw : dmc W) (hμ : IsProbabilityMeasure μ)
    (hz : Measurable z) (hr : ∀ w n, T w = n ↔ reaches d (z w) n)
    (hphys : physical W d (μ.map z)) (hd : regular W d) :
    Corresponds W d μ z T := by
  have hi := (regular_iff_integrable hz hr hphys hd.1 hd.2.1).mp hd
  exact ⟨hr,hphys,terminal_probability hz hr hphys,event_probability hz hr hphys hμ,
    (transfer hz hr hphys (fun a => (τ a : ℝ))).2 hi,
    event_probability hz hr hphys hμ (fun a => estimate d a ≠ msg a),
    posterior_eq hμ hz hphys,fun w => posterior_eq hμ hz hphys _ _ _,
    posterior_test hw hμ hz hr hphys hd⟩

variable {a : Maps X Y M} {N e : ℝ}

/-- From Definition 1 to the terminal law, without a prescribed ambient space. -/
theorem canonicalize (hw : dmc W) (h : Manuscript W a N e μ z T) :
    ∃ halt, valid W (a.code halt) N e ∧ Corresponds W (a.code halt) μ z T := by
  obtain ⟨halt,hr⟩ := choose_halts (a := a) h.stopping
  let d := a.code halt
  have hphys : physical W d (μ.map z) :=
    (sourceLaw_iff_physical h.probability h.measurable W d).mp h.law
  have hd := (regular_iff_integrable h.measurable hr hphys h.positive h.seedPMF).mpr h.finiteMean
  have hc := corresponds_of_physical hw h.probability h.measurable hr hphys hd
  exact ⟨halt,⟨h.budget,h.tolerance,hd,hc.expectedTime.symm.trans_le h.meanBound,
    hc.actualError.symm.trans_le h.errorBound⟩,hc⟩

/-- Exact realization on the measurable subtype of paths that stop. This restriction
has full measure, and makes the stopping time natural-valued at every sample. -/
theorem realize (hw : dmc W) (hd : valid W d N e) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (z : Ω → Path Y M 3) (T : Ω → ℕ),
      Manuscript W (maps d) N e μ z T ∧ Corresponds W d μ z T := by
  have hreg := hd.2.2.1
  obtain ⟨ν,hν⟩ := pathExistence_proof W inferInstance hw M 3 d hreg.1 hreg.2.1
  let S := {x | stops d x}
  let z' : S → Path Y M 3 := Subtype.val
  let μ' := ν.comap z'
  let T' := fun x : S => timeIndex d x.val
  have hz : Measurable z' := measurable_subtype_coe
  have hs : ∀ᵐ x ∂ν, x ∈ S := (hasSum_mass_iff_ae_stops hν).mp hreg.2.2.1
  have he : μ'.map z' = ν := by
    rw [show μ'.map z' = ν.restrict S from map_comap_subtype_coe (stops_measurable d) ν,
      Measure.restrict_eq_self_of_ae_mem hs]
  have hμ : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mp
    (by rw [he]; exact hν.1)
  have hphys : physical W d (μ'.map z') := by rw [he]; exact hν
  have hr : ∀ x n, T' x = n ↔ reaches d (z' x) n := by
    intro x n
    obtain ⟨k,hk⟩ := x.property
    exact ⟨fun ht => (show k = n from (timeIndex_eq_of_reaches hk).symm.trans ht) ▸ hk,
      fun hn => timeIndex_eq_of_reaches hn⟩
  have hc := corresponds_of_physical hw hμ hz hr hphys hreg
  exact ⟨S,inferInstance,μ',z',T',
    ⟨hreg.1,hd.1,hd.2.1,hreg.2.1,hμ,hz,
      (sourceLaw_iff_physical hμ hz W d).mpr hphys,stopping_of_reaches hr,
      (regular_iff_integrable hz hr hphys hreg.1 hreg.2.1).mp hreg,
      hc.expectedTime.trans_le hd.2.2.2.1,hc.actualError.trans_le hd.2.2.2.2⟩,hc⟩

/-- The two definitions admit precisely the same message counts for every real
mean-time budget and tolerance, including the boundary error probabilities. -/
theorem admissible_iff (hw : dmc W) :
    admissible W N M e ↔
      ∃ (a : Maps X Y M) (Ω : Type) (_ : MeasurableSpace Ω)
        (μ : Measure Ω) (z : Ω → Path Y M 3) (T : Ω → ℕ), Manuscript W a N e μ z T := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨A,i,ν,x,t,h,_⟩ := realize hw hd
    exact ⟨maps d,A,i,ν,x,t,h⟩
  · rintro ⟨a,A,i,ν,x,t,h⟩
    obtain ⟨halt,hv,_⟩ := canonicalize hw h
    exact ⟨a.code halt,hv⟩

end VLF.DefinitionOne

