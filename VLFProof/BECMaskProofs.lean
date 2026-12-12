module

public import VLFProof.BECMeasureSpaceProofs
public import VLFProof.PathLawProofs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Basic.ENNReal.BigOperators

/-! The independent reception indicators realize the causal BEC law. -/
public noncomputable section
open InfoTheory InfoTheory.CoverThomas MeasureTheory
open scoped Classical ENNReal
namespace VLF.BEC

variable {M S : ℕ}

abbrev Mask := ℕ → Bool
abbrev Environment (S : ℕ) := Fin S × Mask

open scoped VLF.BEC

def reception (δ : ℝ) (b : Bool) : ℝ := if b then 1-δ else δ

theorem reception_isPMF {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1) : IsPMF (reception δ) := by
  refine ⟨fun b => ?_,?_⟩
  · cases b
    · exact hδ.1
    · exact sub_nonneg.mpr hδ.2.le
  · simp [Fintype.sum_bool,reception]

def maskMeasure (δ : ℝ) (hδ : δ ∈ Set.Ico (0:ℝ) 1) : Measure Mask :=
  Measure.infinitePi fun _ => finiteLaw (reception δ) (reception_isPMF hδ)

instance maskMeasure_probability (δ : ℝ) (hδ : δ ∈ Set.Ico (0:ℝ) 1) :
    IsProbabilityMeasure (maskMeasure δ hδ) := by unfold maskMeasure; infer_instance

def environmentMeasure (δ : ℝ) (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    (d : Scheme Bool Erased M S) (hseed : IsPMF d.seed) : Measure (Environment S) :=
  (finiteLaw d.seed hseed).prod (maskMeasure δ hδ)

instance environmentMeasure_probability (δ : ℝ) (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    (d : Scheme Bool Erased M S) (hseed : IsPMF d.seed) :
    IsProbabilityMeasure (environmentMeasure δ hδ d hseed) := by unfold environmentMeasure; infer_instance

/-- Simultaneous counterfactual histories, with one mask shared by all messages. -/
def generate (d : Scheme Bool Erased M S) (v : Fin S × Fin M) (b : Mask) :
    (n : ℕ) → Hist Erased n :=
  Nat.rec (motive := fun n => Hist Erased n) Fin.elim0
    (fun n y => Fin.snoc y (if b n then some (d.enc n v y) else none))

theorem generate_take (d : Scheme Bool Erased M S) (v : Fin S × Fin M) (b : Mask)
    {n p : ℕ} (h : n ≤ p) : take h (generate d v b p) = generate d v b n := by
  induction p,h using Nat.le_induction with
  | base => rfl
  | succ p hp ih =>
    funext i
    change (Fin.snoc (generate d v b p) _ : Hist Erased (p+1)) (Fin.castSucc (Fin.castLE hp i)) = _
    rw [Fin.snoc_castSucc]
    exact congrFun ih i

theorem generate_output (d : Scheme Bool Erased M S) (v : Fin S × Fin M) (b : Mask)
    (n : ℕ) (i : Fin n) :
    generate d v b n i = if b i.val then some (d.enc i.val v (take i.isLt.le (generate d v b n))) else none := by
  have h := generate_take d v b i.isLt
  have h' := generate_take d v b i.isLt.le
  calc
    _ = generate d v b (i.val+1) (Fin.last i.val) := congrFun h (Fin.last i.val)
    _ = _ := by
      rw [h']
      change (Fin.snoc (generate d v b i.val) _ : Hist Erased (i.val+1)) (Fin.last i.val) = _
      rw [Fin.snoc_last]
      rfl

theorem generate_unique (d : Scheme Bool Erased M S) (v : Fin S × Fin M) (b : Mask)
    (n : ℕ) (y : Hist Erased n)
    (h : ∀ i : Fin n, y i = if b i.val then some (d.enc i.val v (take i.isLt.le y)) else none) :
    generate d v b n = y := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ p ih =>
    have hp : generate d v b p = take (Nat.le_succ p) y :=
      ih _ (fun i => h (Fin.castSucc i))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Fin.snoc (generate d v b p) _ : Hist Erased (p+1)) (Fin.last p) = _
      rw [Fin.snoc_last]
      change (if b p then some (d.enc p v (generate d v b p)) else none) = _
      rw [hp]
      exact (h (Fin.last p)).symm
    · change (Fin.snoc (generate d v b p) _ : Hist Erased (p+1)) (Fin.castSucc j) = _
      rw [Fin.snoc_castSucc]
      exact congrFun hp j

theorem generate_measurable (d : Scheme Bool Erased M S) (n : ℕ) :
    Measurable (fun a : (Fin S × Fin M) × Mask => generate d a.1 a.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let f (a : (Fin S × Fin M) × Hist Erased n) (b : Bool) : Hist Erased (n+1) :=
      Fin.snoc a.2 (if b then some (d.enc n a.1 a.2) else none)
    exact (measurable_of_countable (fun a => f a.1 a.2)).comp
      ((measurable_fst.prodMk ih).prodMk ((measurable_pi_apply n).comp measurable_snd))

@[expose] def coupledPath (d : Scheme Bool Erased M S) (a : Fin M × Environment S) : Path Erased M S :=
  ((a.2.1,a.1),fun i => generate d (a.2.1,a.1) a.2.2 (i+1) (Fin.last i))

theorem coupledPath_measurable (d : Scheme Bool Erased M S) : Measurable (coupledPath d) := by
  refine (measurable_fst.comp measurable_snd |>.prodMk measurable_fst).prodMk
    (Measurable.of_eval fun i => ?_)
  exact ((measurable_pi_apply (Fin.last i)).comp (generate_measurable d (i+1))).comp
    (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))

theorem coupled_cylinder (d : Scheme Bool Erased M S) (a : Fin M × Environment S) (n : ℕ) :
    cylinder n (coupledPath d a) = ((a.2.1,a.1), generate d (a.2.1,a.1) a.2.2 n) := by
  refine Prod.ext rfl (funext fun i => ?_)
  exact (congrFun (generate_take d (a.2.1,a.1) a.2.2 i.isLt) (Fin.last i.val)).symm

theorem maskMeasure_prefix {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1) {n : ℕ} (z : Hist Bool n) :
    (maskMeasure δ hδ).real {b | ∀ i : Fin n, b i.val = z i} = ∏ i : Fin n, reception δ (z i) := by
  let T (i : ℕ) : Set Bool := if hi : i<n then {z ⟨i,hi⟩} else Set.univ
  have hs : {b | ∀ i : Fin n, b i.val = z i} = Set.pi (↑(Finset.range n) : Set ℕ) T := by
    ext b
    constructor
    · intro h i hi
      have h' : i < n := Finset.mem_range.mp hi
      simpa [T,h'] using h ⟨i,h'⟩
    · intro h i
      have hi := h i.val (Finset.mem_range.mpr i.isLt)
      simpa [T,i.isLt] using hi
  rw [hs, Measure.real_def,maskMeasure,Measure.infinitePi_pi,ENNReal.toReal_prod,← Fin.prod_univ_eq_prod_range]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [show T i.val = {z i} by simp [T,i.isLt],finiteLaw_apply_singleton,
      ENNReal.toReal_ofReal ((reception_isPMF hδ).nonneg _)]
  · intro _ _
    exact (Set.to_countable _).measurableSet

theorem coupled_follows (d : Code Bool Erased M) (a : Fin M × Environment 3)
    (n : ℕ) (h : reaches d (coupledPath d a) n) :
    follows d a.2.1 a.2.2 a.1 n (cylinder n (coupledPath d a)).2 := by
  refine ⟨h,?_⟩
  rw [coupled_cylinder]
  exact generate_output d (a.2.1,a.1) a.2.2 n



/-- The received history determines its mask, and any incompatible bit has zero channel mass. -/
private theorem generated_history_condition (d : Scheme Bool Erased M S) (v : Fin S × Fin M)
    (b : Mask) (n : ℕ) (y : Hist Erased n) :
    generate d v b n = y ↔
      (∀ i : Fin n, y i = if (y i).isSome then some (d.enc i.val v (take i.isLt.le y)) else none) ∧
      (∀ i : Fin n, b i.val = (y i).isSome) := by
  constructor
  · rintro rfl
    have hmask (i : Fin n) : b i.val = (generate d v b n i).isSome := by
      rw [generate_output d v b n i]
      cases b i.val <;> rfl
    exact ⟨fun i => by
      have h := generate_output d v b n i
      conv at h => rhs; rw [hmask i]
      exact h, hmask⟩
  · rintro ⟨hy,hb⟩
    exact generate_unique d v b n y (fun i => by rw [hb i]; exact hy i)

@[expose] def messageMeasure (M : ℕ) (hM : 0 < M) : Measure (Fin M) :=
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  finiteLaw (uniformPMF (Fin M)) uniformPMF_isPMF

instance messageMeasure_probability (M : ℕ) (hM : 0 < M) :
    IsProbabilityMeasure (messageMeasure M hM) := by unfold messageMeasure; infer_instance

theorem messageMeasure_singleton {M : ℕ} (hM : 0 < M) (m : Fin M) :
    messageMeasure M hM {m} = ENNReal.ofReal (1 / (M : ℝ)) := by
  letI : Nonempty (Fin M) := ⟨m⟩
  rw [messageMeasure,finiteLaw_apply_singleton]
  simp [uniformPMF]

/-- Pushing forward the independent message, seed, and bit-reception sequence gives the
physical law of the code. This works also at δ = 0. -/
theorem coupled_physical {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1) {d : Scheme Bool Erased M S}
    (hM : 0 < M) (hseed : IsPMF d.seed) :
    physical (bec δ) d
      (((messageMeasure M hM).prod (environmentMeasure δ hδ d hseed)).map (coupledPath d)) := by
  let μ := (messageMeasure M hM).prod (environmentMeasure δ hδ d hseed)
  refine ⟨(Measure.isProbabilityMeasure_map_iff (coupledPath_measurable d).aemeasurable).mpr inferInstance,?_⟩
  rintro n ⟨⟨u,m⟩,y⟩
  let v : Fin S × Fin M := (u,m)
  let compatible : Prop :=
    ∀ i : Fin n, y i = if (y i).isSome then some (d.enc i.val v (take i.isLt.le y)) else none
  let B : Set Mask := {b | ∀ i : Fin n, b i.val = (y i).isSome}
  have hprep : (coupledPath d) ⁻¹' {w | cylinder n w = (v,y)} =
      if compatible then {m} ×ˢ ({u} ×ˢ B) else ∅ := by
    ext a
    rcases a with ⟨m',u',b⟩
    change cylinder n (coupledPath d (m',u',b)) = (v,y) ↔ _
    rw [coupled_cylinder]
    dsimp only [v]
    simp only [Prod.mk.injEq]
    by_cases h : compatible
    · rw [if_pos h]
      simp only [Set.mem_prod,Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨rfl,rfl⟩,he⟩
        exact ⟨rfl,rfl,((generated_history_condition d v b n y).mp he).2⟩
      · rintro ⟨rfl,rfl,hb⟩
        exact ⟨⟨rfl,rfl⟩,(generated_history_condition d v b n y).mpr ⟨h,hb⟩⟩
    · rw [if_neg h]
      constructor
      · rintro ⟨⟨rfl,rfl⟩,he⟩
        exact (h ((generated_history_condition d v b n y).mp he).1).elim
      · exact False.elim
  have hCyl : MeasurableSet {w : Path Erased M S | cylinder n w = (v,y)} :=
    (measurableSet_singleton (v,y)).preimage (cylinder_measurable n)
  change (μ.map (coupledPath d)).real {w | cylinder n w = (v,y)} = _
  rw [Measure.real_def,Measure.map_apply (coupledPath_measurable d) hCyl,hprep]
  rw [fbLaw_eq_prod]
  change (μ (if compatible then {m} ×ˢ ({u} ×ˢ B) else ∅)).toReal =
    prior d v * ∏ i : Fin n, bec δ (d.enc i.val v (take i.isLt.le y)) (y i)
  by_cases h : compatible
  · rw [if_pos h]
    have hrow (i : Fin n) : bec δ (d.enc i.val v (take i.isLt.le y)) (y i) =
        reception δ (y i).isSome := by
      have hi := h i
      cases hY : y i with
      | none => simp [hY,bec,reception]
      | some x =>
        rw [hY] at hi
        have hx : x = d.enc i.val v (take i.isLt.le y) := by simpa using hi
        simp [hY,bec,reception,hx]
    simp_rw [hrow]
    unfold μ environmentMeasure
    rw [Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,
      finiteLaw_apply_singleton,messageMeasure_singleton hM,ENNReal.toReal_ofReal (hseed.nonneg u),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(M:ℝ))]
    change (1/(M:ℝ))*(d.seed u*(maskMeasure δ hδ).real B) = _
    rw [maskMeasure_prefix hδ (fun i => (y i).isSome)]
    simp [prior,v,prodDist,uniformPMF]
    <;> ring
  · rw [if_neg h,measure_empty,ENNReal.toReal_zero]
    have h' : ¬ ∀ i : Fin n, y i =
        if (y i).isSome then some (d.enc i.val v (take i.isLt.le y)) else none := h
    push_neg at h'
    obtain ⟨i,hi⟩ := h'
    have hz : bec δ (d.enc i.val v (take i.isLt.le y)) (y i) = 0 := by
      cases hY : y i with
      | none => simp [hY] at hi
      | some x =>
        rw [hY] at hi
        have hne : x ≠ d.enc i.val v (take i.isLt.le y) := by simpa using hi
        simp [hY,bec,Ne.symm hne]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]

end VLF.BEC
