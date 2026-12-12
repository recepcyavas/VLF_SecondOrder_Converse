module

public import VLFProof.FanoProofs
public import VLFProof.TerminalAverageProofs

/-! Conditional probabilities given a finite padded observation, (90)–(91).
The observation includes the seed. Its output at index i is the symbol received
at use i+1, or none if transmission ended before this use. -/
public noncomputable section
open InfoTheory MeasureTheory Real Filter
open scoped Classical Topology
namespace VLF.Padded

variable {X Y : Type} {M : ℕ}

def prefixObs (n : ℕ) (a : Atom Y M 3) : Fin 3 × Hist (Option Y) n :=
  (seedAt a, fun i => (padded a).2 i.val)

def rawObs {n : ℕ} (u : Fin 3) (y : Hist Y n) : Fin 3 × Hist (Option Y) n :=
  (u,fun i => some (y i))

theorem prefixObs_live {n : ℕ} {a : Atom Y M 3} (h : n ≤ a.1) :
    prefixObs n a = rawObs (seedAt a) (take h a.2.2) := by
  refine Prod.ext rfl ?_
  funext i
  change (if h' : i.val < a.1 then some (a.2.2 ⟨i.val,h'⟩) else none) = _
  rw [dite_eq_left (i.isLt.trans_le h)]
  rfl

private theorem clipped_length_le (n : ℕ) {a b : Atom Y M 3}
    (h : prefixObs n a = prefixObs n b) : min n a.1 ≤ b.1 := by
  by_contra! hlt
  obtain ⟨hn,ha⟩ := lt_min_iff.mp hlt
  have e := congrFun (congrArg Prod.snd h) (⟨b.1,hn⟩ : Fin n)
  simp [prefixObs,padded,ha] at e

variable {W : X → Y → ℝ} {d : Code X Y M}

def prefixPosterior (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) (a : Atom Y M 3) :=
  rho W d (min n a.1) (seedAt a) (take (min_le_right n a.1) a.2.2)

theorem prefixPosterior_live {n : ℕ} {a : Atom Y M 3} (h : n ≤ a.1) :
    prefixPosterior W d n a = rho W d n (seedAt a) (take h a.2.2) := by
  unfold prefixPosterior
  generalize_proofs hle
  revert hle
  rw [min_eq_left h]
  exact fun _ => rfl

theorem prefixPosterior_ended {n : ℕ} {a : Atom Y M 3} (h : a.1 ≤ n) :
    prefixPosterior W d n a = terminal W d a := by
  unfold prefixPosterior
  generalize_proofs hle
  revert hle
  rw [min_eq_right h]
  exact fun _ => rfl

theorem prefixPosterior_observable (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ)
    {a b : Atom Y M 3} (h : prefixObs n a = prefixObs n b) :
    prefixPosterior W d n a = prefixPosterior W d n b := by
  have hu : seedAt a = seedAt b := (congrArg Prod.fst h : (prefixObs n a).1 = (prefixObs n b).1)
  have hk : min n a.1 = min n b.1 := le_antisymm
    (le_min (min_le_left _ _) (clipped_length_le n h))
    (le_min (min_le_left _ _) (clipped_length_le n h.symm))
  have he (k : ℕ) (hk : k ≤ n) (ha : k ≤ a.1) (hb : k ≤ b.1) :
      take ha a.2.2 = take hb b.2.2 := by
    funext i
    have e := congrFun (congrArg Prod.snd h) (Fin.castLE hk i)
    simp only [prefixObs,padded,Fin.val_castLE,dite_eq_left (i.isLt.trans_le ha),
      dite_eq_left (i.isLt.trans_le hb),Option.some.injEq] at e
    exact e
  unfold prefixPosterior
  rw [hu]
  generalize_proofs ha hb
  revert ha hb
  rw [hk]
  exact fun ha hb => congrArg (rho W d _ _) (he _ (min_le_left _ _) ha hb)

/-- On a terminal atom the conditional probabilities stabilize once the prefix
includes the entire received word. This implies the almost sure limit (91). -/
theorem prefixPosterior_limit (W : X → Y → ℝ) (d : Code X Y M) (a : Atom Y M 3)
    (m : Fin M) : Tendsto (fun n => prefixPosterior W d n a m) atTop (𝓝 (terminal W d a m)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop a.1] with n hn
  rw [prefixPosterior_ended hn]

private def reachesPrefix (d : Code X Y M) (n : ℕ) (u : Fin 3) (y : Hist Y n) :=
  ∀ i : Fin n, ¬ d.halt i.val u (take i.isLt.le y)

private theorem reachesPrefix_iff {a : Atom Y M 3} {w : Path Y M 3}
    (ha : w ∈ terminalFiber d a) (n : ℕ) :
    reachesPrefix d n w.1.1 (cylinder n w).2 ↔ n ≤ a.1 := by
  constructor
  · intro h
    by_contra! hlt
    exact h ⟨a.1,hlt⟩ ha.1.1
  · intro h i
    exact ha.1.2 ⟨i.val,i.isLt.trans_le h⟩

variable [Fintype Y]

/-- A bounded observation on the event τ ≥ n can be evaluated under the
finite feedback law. The multiplier is allowed to depend on the true message. -/
private theorem live_average (hw : dmc W) (hd : regular W d) (n : ℕ)
    (A : Fin 3 → Hist Y n → Fin M → ℝ) :
    avg W d (fun a => if h : n ≤ a.1 then A (seedAt a) (take h a.2.2) (msg a) else 0) =
      ∑ q : (Fin 3 × Fin M) × Hist Y n, fbLaw (prior d) W d.enc n q *
        (if reachesPrefix d n q.1.1 q.2 then A q.1.1 q.2 q.1.2 else 0) := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨μ,hμ⟩ := pathExistence_proof W inferInstance hw M 3 d hd.1 hd.2.1
  let _ := hμ.1
  have hs := (hasSum_mass_iff_ae_stops hμ).mp hd.2.2.1
  let G := fun q : (Fin 3 × Fin M) × Hist Y n =>
    if reachesPrefix d n q.1.1 q.2 then A q.1.1 q.2 q.1.2 else 0
  have h (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      G (cylinder n w) = if h : n ≤ a.1 then A (seedAt a) (take h a.2.2) (msg a) else 0 := by
    unfold G
    rw [show (cylinder n w).1.1 = w.1.1 from rfl, reachesPrefix_iff ha]
    by_cases hn : n ≤ a.1
    · rw [ite_eq_left hn,dite_eq_left hn,← take_cylinder hn,
        show w.1.1 = (cylinder a.1 w).1.1 from rfl,
        show (cylinder n w).1.2 = (cylinder a.1 w).1.2 from rfl,ha.2]
      rfl
    · rw [ite_eq_right hn,dite_eq_right hn]
  exact ((transfer_terminal_integral hμ hs h).2 (integrable_prefix_function n G)).symm.trans
    (physical_prefix_integral hw.2.2 hd.1 hd.2.1 hμ n G)

variable [Fintype X]

private theorem live_posterior_test (hw : dmc W) (hd : regular W d) (n : ℕ) (m : Fin M)
    (D : Set (Fin 3 × Hist (Option Y) n)) :
    avg W d (fun a => if n ≤ a.1 then flag (msg a = m ∧ prefixObs n a ∈ D) else 0) =
    avg W d (fun a => if n ≤ a.1 then prefixPosterior W d n a m *
      flag (prefixObs n a ∈ D) else 0) := by
  let A := fun u (y : Hist Y n) (i : Fin M) => flag (i = m ∧ rawObs u y ∈ D)
  let B := fun u (y : Hist Y n) (_ : Fin M) => rho W d n u y m * flag (rawObs u y ∈ D)
  have eA (a : Atom Y M 3) :
      (if n ≤ a.1 then flag (msg a = m ∧ prefixObs n a ∈ D) else 0) =
      (if h : n ≤ a.1 then A (seedAt a) (take h a.2.2) (msg a) else 0) := by
    by_cases h : n ≤ a.1
    · rw [ite_eq_left h,dite_eq_left h,prefixObs_live h]
    · simp [h]
  have eB (a : Atom Y M 3) :
      (if n ≤ a.1 then prefixPosterior W d n a m * flag (prefixObs n a ∈ D) else 0) =
      (if h : n ≤ a.1 then B (seedAt a) (take h a.2.2) (msg a) else 0) := by
    by_cases h : n ≤ a.1
    · rw [ite_eq_left h,dite_eq_left h,prefixObs_live h,prefixPosterior_live h]
    · simp [h]
  simp_rw [eA,eB]
  rw [live_average hw hd n A,live_average hw hd n B]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i : Fin M) (y : Hist Y n) => fbLaw (prior d) W d.enc n ((u,i),y) *
      (if reachesPrefix d n u y then B u y i else 0))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hl : reachesPrefix d n u y
  · by_cases hD : rawObs u y ∈ D
    · simp only [hl,ite_true,A,B,hD,and_true,flag,mul_ite,mul_zero,mul_one,
        Finset.sum_ite_eq',Finset.mem_univ,← Finset.sum_mul, ← historyMass_eq_sum]
      rw [joint_law_factor]
      by_cases h0 : historyMass W d n u y = 0
      · have hle : fbLaw (prior d) W d.enc n ((u,m),y) ≤ historyMass W d n u y := by
          rw [historyMass_eq_sum]
          exact Finset.single_le_sum (f := fun i => fbLaw (prior d) W d.enc n ((u,i),y)) (fun i _ =>
            (fbLaw_isPMF (enc := d.enc) (prior_isPMF hd.1 hd.2.1) hw.2.2 n).nonneg _) (Finset.mem_univ m)
        rw [h0, zero_mul,← joint_law_factor]
        exact le_antisymm (hle.trans_eq h0)
          ((fbLaw_isPMF (enc := d.enc) (prior_isPMF hd.1 hd.2.1) hw.2.2 n).nonneg _)
      · have hr : rho W d n u y m =
            uniformPMF (Fin M) m * observation W d n m (u,y) / historyMass W d n u y :=
          ite_eq_right h0
        rw [hr,mul_div_cancel₀ _ h0]
    · simp [hl,A,B,hD,flag]
  · simp [hl]

private theorem observable_event {B : Set (Atom Y M 3)}
    (h : ∀ a b, padded a = padded b → a ∈ B → b ∈ B) :
    @MeasurableSet _ (observed Y M 3) B := by
  let _ : MeasurableSpace (Option Y) := ⊤
  let _ : MeasurableSingletonClass (Option Y) := ⟨fun _ => trivial⟩
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨padded '' B, ((Set.to_countable B).image padded).measurableSet, ?_⟩
  ext a
  exact ⟨fun ⟨b,hb,e⟩ => h b a e hb,fun ha => ⟨a,ha,rfl⟩⟩

omit [Fintype X] in
theorem prefixPosterior_isPMF (hw : dmc W) (hd : regular W d) (n : ℕ) (a : Atom Y M 3) :
    IsPMF (prefixPosterior W d n a) := rho_isPMF hw.2.2 hd _ _ _

/-- The defining conditional-probability test on every event of (U,Ỹⁿ).
Earlier stops are tested against the full padded posterior. -/
theorem prefixPosterior_test (hw : dmc W) (hd : regular W d) (n : ℕ) (m : Fin M)
    (D : Set (Fin 3 × Hist (Option Y) n)) :
    prob W d (fun a => msg a = m ∧ prefixObs n a ∈ D) =
      avg W d (fun a => prefixPosterior W d n a m * flag (prefixObs n a ∈ D)) := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  let B := {a : Atom Y M 3 | a.1 < n ∧ prefixObs n a ∈ D}
  have hB : @MeasurableSet _ (observed Y M 3) B := by
    apply observable_event
    intro a b e ha
    have ht : a.1 = b.1 := tau_eq_of_padded_eq e
    have he : prefixObs n a = prefixObs n b :=
      congrArg (fun z : Fin 3 × (ℕ → Option Y) => (z.1,fun i : Fin n => z.2 i.val)) e
    exact ⟨ht ▸ ha.1,he ▸ ha.2⟩
  have h₁ := ((paddedPosterior_proof W inferInstance hw M d hd).2.2 m).2 B hB
  have h₂ := live_posterior_test hw hd n m D
  let F := fun a : Atom Y M 3 => flag (msg a = m ∧ a ∈ B)
  let G := fun a : Atom Y M 3 => terminal W d a m * flag (a ∈ B)
  let J := fun a : Atom Y M 3 =>
    if n ≤ a.1 then flag (msg a = m ∧ prefixObs n a ∈ D) else 0
  let K := fun a : Atom Y M 3 =>
    if n ≤ a.1 then prefixPosterior W d n a m * flag (prefixObs n a ∈ D) else 0
  have hiF : integrable W d F := terminal_integrable_flag hw.2.2 hd _
  have hiG : integrable W d G := by
    apply integrable_of_bounded hw.2.2 hd (K := 1)
    intro a
    have hp : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hd _ _ _
    rw [abs_of_nonneg (mul_nonneg (hp.nonneg _) (flag_nonneg _))]
    exact (mul_le_of_le_one_right (hp.nonneg m) (flag_le_one _)).trans (hp.le_one _)
  have hiJ : integrable W d J := by
    apply integrable_of_bounded hw.2.2 hd (K := 1)
    intro a
    unfold J
    split
    · rw [abs_of_nonneg (flag_nonneg _)]
      exact flag_le_one _
    · norm_num
  have hiK : integrable W d K := by
    apply integrable_of_bounded hw.2.2 hd (K := 1)
    intro a
    have hp := prefixPosterior_isPMF hw hd n a
    unfold K
    split
    · rw [abs_of_nonneg (mul_nonneg (hp.nonneg _) (flag_nonneg _))]
      exact (mul_le_of_le_one_right (hp.nonneg m) (flag_le_one _)).trans (hp.le_one _)
    · norm_num
  have hF (a : Atom Y M 3) :
      flag (msg a = m ∧ prefixObs n a ∈ D) = F a + J a := by
    by_cases h : n ≤ a.1
    · simp [F,J,B,h,not_lt.mpr h,flag]
    · simp [F,J,B,h,lt_of_not_ge h]
  have hG (a : Atom Y M 3) :
      prefixPosterior W d n a m * flag (prefixObs n a ∈ D) = G a + K a := by
    by_cases h : n ≤ a.1
    · simp [G,K,B,h,not_lt.mpr h,flag]
    · simp [G,K,B,h,lt_of_not_ge h,prefixPosterior_ended (lt_of_not_ge h).le]
  unfold prob
  simp_rw [hF,hG]
  rw [terminal_avg_add hiF hiJ,terminal_avg_add hiG hiK]
  exact congrArg₂ (· + ·) h₁ h₂

end VLF.Padded
