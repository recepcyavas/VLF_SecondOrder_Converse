module

public import VLFProof.SecondOrderStructureProofs

/-! Series-backed and domain-checked forms of the statistics used in (21), (37)–(39).
Their values are characterized by convergent sums, independently of the value of
real division at zero or a real tsum on a nonsummable series. -/
@[expose] public noncomputable section
open InfoTheory Filter Real
open scoped Classical Topology
namespace VLF
variable {X Y : Type} [Fintype Y] {M S : ℕ}

/-- A value is returned exactly when the weighted series converges. -/
def checkedAverage (W : X → Y → ℝ) (d : Scheme X Y M S) (f : Atom Y M S → ℝ) :
    Option ℝ := if integrable W d f then some (avg W d f) else none

omit [Fintype Y] in
theorem checkedAverage_iff {W : X → Y → ℝ} {d : Scheme X Y M S}
    {f : Atom Y M S → ℝ} {v : ℝ} :
    checkedAverage W d f = some v ↔ HasSum (fun a => mass W d a*f a) v := by
  constructor
  · unfold checkedAverage
    split
    · rename_i h
      intro he
      exact (Option.some.inj he) ▸ h.hasSum
    · simp
  · intro h
    rw [checkedAverage,ite_eq_left (show integrable W d f from h.summable)]
    exact congrArg some h.tsum_eq

/-- An event must have strictly positive probability. The numerator is tested
only on the event, so this covers integrands that are integrable there alone. -/
def checkedConditional (W : X → Y → ℝ) (d : Code X Y M)
    (B : Atom Y M 3 → Prop) (f : Atom Y M 3 → ℝ) : Option ℝ :=
  if 0 < prob W d B then
    (checkedAverage W d (fun a => f a * flag (B a))).map (fun x => x / prob W d B)
  else none

omit [Fintype Y] in
theorem checkedConditional_null {W : X → Y → ℝ} {d : Code X Y M}
    {B : Atom Y M 3 → Prop} (h : prob W d B = 0) (f : Atom Y M 3 → ℝ) :
    checkedConditional W d B f = none := by simp [checkedConditional,h]

theorem checkedConditional_iff {X Y : Type} [Fintype Y] {M : ℕ} {W : X → Y → ℝ} {d : Code X Y M}
    {B : Atom Y M 3 → Prop} {f : Atom Y M 3 → ℝ} {v : ℝ} :
    checkedConditional W d B f = some v ↔
      0 < prob W d B ∧ HasSum (fun a => mass W d a*(f a * flag (B a))) (v * prob W d B) := by
  constructor
  · intro h
    by_cases hp : 0 < prob W d B
    · rw [checkedConditional,ite_eq_left hp] at h
      obtain ⟨x,hx,hv⟩ := Option.map_eq_some_iff.mp h
      rw [← (div_eq_iff hp.ne').mp hv]
      exact ⟨hp,checkedAverage_iff.mp hx⟩
    · simp [checkedConditional,hp] at h
  · rintro ⟨hp,hs⟩
    rw [checkedConditional,ite_eq_left hp,checkedAverage_iff.mpr hs]
    simp [hp.ne']

omit [Fintype Y] in
theorem checkedConditional_some {W : X → Y → ℝ} {d : Code X Y M}
    {B : Atom Y M 3 → Prop} {f : Atom Y M 3 → ℝ}
    (hp : 0 < prob W d B) (hf : integrable W d f) :
    checkedConditional W d B f = some (conditional W d B f) := by
  have hI : integrable W d (fun a => f a * flag (B a)) := by
    apply Summable.of_norm_bounded hf.norm
    intro a
    by_cases h : B a <;> simp [flag,h]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [checkedConditional,ite_eq_left hp,checkedAverage,ite_eq_left hI]
  rfl

/-- The operational maximum is defined exactly on the budget and tolerance
domain in (21). The result includes a witness, not merely a supremum. -/
def checkedMaximum (W : X → Y → ℝ) (N e : ℝ) : Option ℕ :=
  if dmc W ∧ 0 < N ∧ e ∈ Set.Ico (0:ℝ) 1 then some (mStar W N e) else none

variable [Fintype X]
theorem maximum_spec {W : X → Y → ℝ} {N e : ℝ} {m : ℕ} :
    checkedMaximum W N e = some m ↔
      dmc W ∧ 0 < N ∧ e ∈ Set.Ico (0:ℝ) 1 ∧ IsGreatest (sizes W N e) m := by
  constructor
  · unfold checkedMaximum
    split
    · rename_i h
      rintro he
      exact ⟨h.1,h.2.1,h.2.2,Option.some.inj he ▸ operationalMaximum_proof W h.1 N e h.2.1 h.2.2⟩
    · simp
  · rintro ⟨hw,hN,he,hm⟩
    rw [checkedMaximum,ite_eq_left ⟨hw,hN,he⟩]
    exact congrArg some ((operationalMaximum_proof W hw N e hN he).unique hm)

/-- Convergence of defined conditional expectations. A missing value on
any sufficiently late index would violate the conclusion. -/
def conditionalLimit (W : X → Y → ℝ) (s : Family X Y)
    (B : ∀ j, Atom Y (s.M j) 3 → Prop) (f : ∀ j, Atom Y (s.M j) 3 → ℝ)
    (scale : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ j in atTop, ∃ v : ℝ,
    checkedConditional W (s.code j) (B j) (f j) = some v ∧
    0 < scale j ∧ |v/scale j-c| < t

omit [Fintype X] [Fintype Y] in
private theorem conditionalLimit_of_tendsto {W : X → Y → ℝ} {s : Family X Y}
    {B : ∀ j, Atom Y (s.M j) 3 → Prop} {f : ∀ j, Atom Y (s.M j) 3 → ℝ}
    {scale : ℕ → ℝ} {c : ℝ} (hp : ∀ᶠ j in atTop, 0 < prob W (s.code j) (B j))
    (hf : ∀ j, integrable W (s.code j) (f j)) (hs : ∀ j, 0 < scale j)
    (h : Tendsto (fun j => conditional W (s.code j) (B j) (f j) / scale j) atTop (𝓝 c)) :
    conditionalLimit W s B f scale c := by
  intro t ht
  filter_upwards [hp,Metric.tendsto_nhds.mp h t ht] with j hj hv
  exact ⟨_,checkedConditional_some hj (hf j),hs j,by simpa only [Real.dist_eq] using hv⟩

theorem conditional_branches {W : X → Y → ℝ} (hsib : sibsonInput W)
    {e : ℝ} {s : Family X Y} (h : firstOrder W e s) :
    let A := fun j => ambiguous W (s.code j)
    let B := fun j => clearEvent W (s.code j)
    let E := fun j => wrong W (s.code j)
    let T := fun j (a : Atom Y (s.M j) 3) => (τ a : ℝ)
    let Z := fun j => risk W (s.code j)
    conditionalLimit W s B Z (fun _ => 1) 0 ∧
    conditionalLimit W s A (fun j a => 1-Z j a) (fun _ => 1) 0 ∧
    conditionalLimit W s A T s.N 0 ∧ conditionalLimit W s B T s.N (1/(1-e)) ∧
    ∀ ν : ℝ, 0 < ν →
      let tail := fun j a => flag (ν*s.N j < T j a)
      conditionalLimit W s E tail (fun _ => 1) 0 ∧ conditionalLimit W s A tail (fun _ => 1) 0 := by
  dsimp only
  have hd (j : ℕ) := (h.2.2.2.1 j).2.2.1
  have hn (j : ℕ) := (h.2.2.2.1 j).1
  obtain ⟨ht,htime⟩ := firstOrderStructure_proof W hsib e s h
  obtain ⟨hA,hB⟩ := branchMeans_proof W hsib e s h
  obtain ⟨hp,hZ,hZ'⟩ := ht.2.2.2.2
  have hE := hp.mono (fun _ h => h.1)
  have ha := hp.mono (fun _ h => h.2.1)
  have hb := hp.mono (fun _ h => h.2.2)
  have hz (j : ℕ) := risk_integrable h.1.2.2 (hd j)
  refine ⟨conditionalLimit_of_tendsto hb hz (fun _ => zero_lt_one) ?_,
    conditionalLimit_of_tendsto ha (fun j => terminal_integrable_sub
      (integrable_of_bounded h.1.2.2 (hd j) (K := 1) (by simp)) (hz j)) (fun _ => zero_lt_one) ?_,
    conditionalLimit_of_tendsto ha (fun j => (hd j).2.2.2) hn hA,
    conditionalLimit_of_tendsto hb (fun j => (hd j).2.2.2) hn hB,?_⟩
  · simpa only [div_one] using hZ
  · simpa only [div_one] using hZ'
  · intro ν hν
    obtain ⟨h1,h2⟩ := htime.2.2.2.2 ν hν
    constructor
    · apply conditionalLimit_of_tendsto hE (fun j => terminal_integrable_flag h.1.2.2 (hd j) _)
        (fun _ => zero_lt_one)
      simpa only [div_one,tailGiven] using h1
    · apply conditionalLimit_of_tendsto ha (fun j => terminal_integrable_flag h.1.2.2 (hd j) _)
        (fun _ => zero_lt_one)
      simpa only [div_one,tailGiven] using h2

end VLF
