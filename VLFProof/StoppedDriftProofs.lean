module

public import VLFProof.PathLawProofs
public import VLFProof.PointwiseProofs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public noncomputable section

open InfoTheory MeasureTheory Filter
open scoped Classical Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M S : ℕ}

/-- The mass of the information available to the decoder at time n. -/
@[expose] def historyMass (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ)
    (u : Fin S) (y : Hist Y n) : ℝ :=
  outDist (uniformPMF (Fin M)) (observation W d n) (u,y)

/-- The row that would be used for each message at the given history. -/
@[expose] def rowsAt (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ) (u : Fin S)
    (y : Hist Y n) : Fin M → Y → ℝ :=
  fun m => W (d.enc n (u,m) y)

theorem historyMass_eq_sum {X Y : Type} [Fintype X] [Fintype Y] {M S : ℕ}
    (W : X → Y → ℝ) (d : Scheme X Y M S)
    (n : ℕ) (u : Fin S) (y : Hist Y n) :
    historyMass W d n u y = ∑ m, fbLaw (prior d) W d.enc n ((u,m),y) := by
  unfold historyMass outDist
  simp_rw [joint_law_factor]

theorem historyMass_nonneg {W : X → Y → ℝ} (hw : IsChannel W) {d : Scheme X Y M S}
    (hd : regular W d) (n : ℕ) (u : Fin S) (y : Hist Y n) :
    0 ≤ historyMass W d n u y := by
  rw [historyMass_eq_sum]
  exact Finset.sum_nonneg fun m _ =>
    (fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw n).nonneg _

theorem historyMass_snoc {W : X → Y → ℝ} (hw : IsChannel W) {d : Scheme X Y M S}
    (hd : regular W d) (n : ℕ) (u : Fin S) (y : Hist Y n) (z : Y) :
    historyMass W d (n+1) u (Fin.snoc y z) =
      historyMass W d n u y * outDist (rho W d n u y) (rowsAt W d n u y) z := by
  rw [historyMass_eq_sum W d (n+1)]
  simp_rw [fbLaw_snoc, joint_law_factor, outDist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hp : 0 ≤ uniformPMF (Fin M) m := by unfold uniformPMF; positivity
  have hobs := observation_isChannel hw hd.2.1 n
  have hm : uniformPMF (Fin M) m * observation W d n m (u,y) ≤ historyMass W d n u y :=
    Finset.single_le_sum (fun j _ =>
      mul_nonneg (by unfold uniformPMF; positivity) ((hobs j).nonneg _)) (Finset.mem_univ m)
  by_cases h : historyMass W d n u y = 0
  · rw [h, zero_mul]
    have hz : uniformPMF (Fin M) m * observation W d n m (u,y) = 0 :=
      le_antisymm (h ▸ hm) (mul_nonneg hp ((hobs m).nonneg _))
    rw [hz, zero_mul]
  · have hr : rho W d n u y m =
        uniformPMF (Fin M) m * observation W d n m (u,y) / historyMass W d n u y := ite_eq_right h
    rw [hr, ← mul_assoc, mul_div_cancel₀ _ h]
    rfl

theorem initial_rho {X Y : Type} [Fintype X] [Fintype Y] {M S : ℕ}
    {W : X → Y → ℝ} {d : Scheme X Y M S} (hM : 0 < M)
    (u : Fin S) (y : Hist Y 0) : rho W d 0 u y = uniformPMF (Fin M) := by
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have hs : ∑ j : Fin M, uniformPMF (Fin M) j = 1 := uniformPMF_isPMF.sum_eq_one
  have hq : outDist (uniformPMF (Fin M)) (observation W d 0) (u,y) = d.seed u := by
    simp only [outDist, observation, fbLaw, ← Finset.sum_mul, hs, one_mul]
  funext m
  simp only [rho,posterior,hq]
  split
  · rfl
  · rename_i hn
    change uniformPMF (Fin M) m * d.seed u / d.seed u = uniformPMF (Fin M) m
    exact mul_div_cancel_right₀ _ hn

/-- The decoder's one-step conditional expectation, integrated over the next output.
    The zero-mass histories disappear before using Bayes' rule. -/
theorem average_next_posterior {W : X → Y → ℝ} (hw : dmc W) {d : Code X Y M}
    (hd : regular W d) (n : ℕ) (u : Fin 3) (y : Hist Y n) (f : (Fin M → ℝ) → ℝ) :
    (∑ z, historyMass W d (n+1) u (Fin.snoc y z) * f (rho W d (n+1) u (Fin.snoc y z))) =
      historyMass W d n u y * updateAvg (rho W d n u y) (rowsAt W d n u y) f := by
  unfold updateAvg expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : 0 < historyMass W d (n+1) u (Fin.snoc y z)
  · have hb := (bayesStep_proof W) hw M d hd n u y z hz
    rw [hb.2,historyMass_snoc hw.2.2 hd]
    unfold rowsAt
    ring
  · have hzero : historyMass W d (n+1) u (Fin.snoc y z) = 0 :=
      le_antisymm (le_of_not_gt hz) (historyMass_nonneg hw.2.2 hd _ _ _)
    rw [hzero,zero_mul]
    have hm := historyMass_snoc hw.2.2 hd n u y z
    rw [hzero] at hm
    calc
      0 = (historyMass W d n u y * outDist (rho W d n u y) (rowsAt W d n u y) z) *
          f (posterior (rho W d n u y) (rowsAt W d n u y) z) := by rw [← hm, zero_mul]
      _ = _ := by ring


/-- At time n the decoder has declined to stop at all histories through time n. -/
def aliveAt (d : Scheme X Y M S) (n : ℕ) (u : Fin S) (y : Hist Y n) : Prop :=
  ∀ k : ℕ, ∀ hk : k ≤ n, ¬ d.halt k u (take hk y)

theorem aliveAt_iff_lt_timeIndex {X Y : Type} [Fintype X] [Fintype Y] {M S : ℕ}
    {d : Scheme X Y M S} {w : Path Y M S} (hs : stops d w)
    (n : ℕ) : aliveAt d n w.1.1 (cylinder n w).2 ↔ n < timeIndex d w := by
  obtain ⟨k,hk⟩ := hs
  rw [timeIndex_eq_of_reaches hk]
  constructor
  · intro h
    exact lt_of_not_ge fun hkn => h k hkn hk.1
  · intro h j hj
    exact hk.2 ⟨j,hj.trans_lt h⟩

variable {W : X → Y → ℝ} {d : Code X Y M}

/-- The increment's expectation after a pre-use multiplier, using finite cylinder expectations. -/
theorem finite_weighted_posterior_step (hw : dmc W) (hd : regular W d)
    (n : ℕ) (A : Fin 3 → Hist Y n → ℝ) (f : (Fin M → ℝ) → ℝ) :
    (∑ q : (Fin 3 × Fin M) × Hist Y (n+1), fbLaw (prior d) W d.enc (n+1) q *
      (A q.1.1 (Fin.init q.2) * f (rho W d (n+1) q.1.1 q.2))) =
    ∑ q : (Fin 3 × Fin M) × Hist Y n, fbLaw (prior d) W d.enc n q *
      (A q.1.1 q.2 * updateAvg (rho W d n q.1.1 q.2) (rowsAt W d n q.1.1 q.2) f) := by
  have hgroup (k : ℕ) (B : Fin 3 → Hist Y k → ℝ) :
      (∑ q : (Fin 3 × Fin M) × Hist Y k, fbLaw (prior d) W d.enc k q * B q.1.1 q.2) =
        ∑ u, ∑ y, historyMass W d k u y * B u y := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← historyMass_eq_sum]
  rw [hgroup (n+1) (fun u y => A u (Fin.init y) * f (rho W d (n+1) u y)),
    hgroup n (fun u y => A u y * updateAvg (rho W d n u y) (rowsAt W d n u y) f)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [InfoTheory.sum_snoc n]
  simp only [Fin.init_snoc]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_left_comm _ (A u y)]
  rw [← Finset.mul_sum, average_next_posterior hw hd, mul_left_comm]


section MeasurablePaths

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The posterior calculated from the complete finite history of a path. -/
def pathRho (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ) (w : Path Y M S) :=
  rho W d n w.1.1 (cylinder n w).2

def pathRows (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ) (w : Path Y M S) :=
  rowsAt W d n w.1.1 (cylinder n w).2

@[expose] def pathAlive (d : Scheme X Y M S) (n : ℕ) (w : Path Y M S) :=
  flag (aliveAt d n w.1.1 (cylinder n w).2)

theorem measurable_prefix_function (n : ℕ) (f : (Fin S × Fin M) × Hist Y n → ℝ) :
    Measurable (fun w : Path Y M S => f (cylinder n w)) :=
  (measurable_of_countable f).comp (cylinder_measurable n)

theorem integrable_prefix_function {μ : Measure (Path Y M S)} [IsFiniteMeasure μ]
    (n : ℕ) (f : (Fin S × Fin M) × Hist Y n → ℝ) :
    Integrable (fun w : Path Y M S => f (cylinder n w)) μ := by
  refine Integrable.of_bound (measurable_prefix_function n f).aestronglyMeasurable
    (∑ a, ‖f a‖) (ae_of_all _ fun a => ?_)
  exact Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ (cylinder n a))

theorem path_step (hw : dmc W) (hd : regular W d) {μ : Measure (Path Y M 3)}
    (hμ : physical W d μ) (n : ℕ) (f : (Fin M → ℝ) → ℝ) :
    (∫ w, pathAlive d n w * (f (pathRho W d (n+1) w) - f (pathRho W d n w)) ∂μ) =
      ∫ w, pathAlive d n w * change (pathRho W d n w) (pathRows W d n w) f ∂μ := by
  let := hμ.1
  let A := fun u y => flag (aliveAt d n u y)
  let G := fun q : (Fin 3 × Fin M) × Hist Y (n+1) =>
    A q.1.1 (Fin.init q.2) * f (rho W d (n+1) q.1.1 q.2)
  let H := fun q : (Fin 3 × Fin M) × Hist Y n =>
    A q.1.1 q.2 * f (rho W d n q.1.1 q.2)
  let J := fun q : (Fin 3 × Fin M) × Hist Y n =>
    A q.1.1 q.2 * updateAvg (rho W d n q.1.1 q.2) (rowsAt W d n q.1.1 q.2) f
  change (∫ w, pathAlive d n w * (f (pathRho W d (n+1) w) - f (pathRho W d n w)) ∂μ) = _
  simp_rw [change,mul_sub]
  change (∫ w, G (cylinder (n+1) w) - H (cylinder n w) ∂μ) =
    ∫ w, J (cylinder n w) - H (cylinder n w) ∂μ
  rw [integral_sub (integrable_prefix_function _ _) (integrable_prefix_function _ _),
    integral_sub (integrable_prefix_function _ _) (integrable_prefix_function _ _)]
  congr 1
  rw [physical_prefix_integral hw.2.2 hd.1 hd.2.1 hμ, physical_prefix_integral hw.2.2 hd.1 hd.2.1 hμ]
  exact finite_weighted_posterior_step hw hd n A f


private theorem sum_clipped_increments (v : ℕ → ℝ) (T k : ℕ) :
    (∑ i ∈ Finset.range k, flag (i < T) * (v (i+1) - v i)) = v (min k T) - v 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hk : k < T
    · simp [flag,hk,min_eq_left hk.le]
    · have htk : T ≤ k := le_of_not_gt hk
      simp [flag,hk,min_eq_right htk,min_eq_right (htk.trans (Nat.le_succ k))]

private theorem sum_clipped_values (v : ℕ → ℝ) (T k : ℕ) :
    (∑ i ∈ Finset.range k, flag (i < T) * v i) = ∑ i ∈ Finset.range (min k T), v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    by_cases hk : k < T
    · simp [flag,hk,min_eq_left hk.le,Finset.sum_range_succ]
    · have htk : T ≤ k := le_of_not_gt hk
      simp [flag,hk,min_eq_right htk,min_eq_right (htk.trans (Nat.le_succ k))]

/-- Optional stopping for a statistic that grows at most linearly along histories. -/
theorem stopped_posterior_drift_of_growth (hw : dmc W) (hd : regular W d)
    (f : (Fin M → ℝ) → ℝ) {K L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hf : ∀ n u y, |f (rho W d n u y)| ≤ K + L * n)
    (hg : ∀ n u y, |change (rho W d n u y) (rowsAt W d n u y) f| ≤ J) :
    (integrable W d (fun a => f (terminal W d a))) ∧
    avg W d (fun a => f (terminal W d a)) - f (uniformPMF (Fin M)) =
      accumulated W d (fun p P => change p P f) := by
  obtain ⟨μ,hμ⟩ := pathExistence_proof W inferInstance hw M 3 d hd.1 hd.2.1
  let := hμ.1
  obtain ⟨_,hreg,_⟩ := finiteTerminalLaw_proof W inferInstance hw M 3 d hd.1 hd.2.1 μ hμ
  obtain ⟨hstop,hint⟩ := hreg.mp hd
  let T := timeIndex d
  let v := fun n w => f (pathRho W d n w)
  let D := fun n w => change (pathRho W d n w) (pathRows W d n w) f
  let A := fun n w => pathAlive d n w
  let F := fun k w => ∑ i ∈ Finset.range k, A i w * (v (i+1) w - v i w)
  let G := fun k w => ∑ i ∈ Finset.range k, A i w * D i w
  have hFint (i : ℕ) : Integrable (fun w => A i w * (v (i+1) w - v i w)) μ := by
    simp_rw [mul_sub]
    exact (integrable_prefix_function (μ := μ) (i+1)
      (fun q => flag (aliveAt d i q.1.1 (Fin.init q.2)) * f (rho W d (i+1) q.1.1 q.2))).sub
      (integrable_prefix_function (μ := μ) i
        (fun q => flag (aliveAt d i q.1.1 q.2) * f (rho W d i q.1.1 q.2)))
  have hGint (i : ℕ) : Integrable (fun w => A i w * D i w) μ :=
    integrable_prefix_function i (fun q => flag (aliveAt d i q.1.1 q.2) *
      change (rho W d i q.1.1 q.2) (rowsAt W d i q.1.1 q.2) f)
  have hFG (k : ℕ) : (∫ w, F k w ∂μ) = ∫ w, G k w ∂μ := by
    unfold F G
    rw [integral_finsetSum _ (fun i _ => hFint i), integral_finsetSum _ (fun i _ => hGint i)]
    exact Finset.sum_congr rfl fun i _ => path_step hw hd hμ i f
  have hclip (w : Path Y M 3) (hs : stops d w) (k : ℕ) :
      F k w = v (min k (T w)) w - v 0 w ∧
      G k w = ∑ i ∈ Finset.range (min k (T w)), D i w := by
    have hA (i : ℕ) : A i w = flag (i < T w) :=
      congrArg flag (propext (aliveAt_iff_lt_timeIndex hs i))
    exact ⟨by simpa only [F,hA] using sum_clipped_increments (fun i => v i w) (T w) k,
      by simpa only [G,hA] using sum_clipped_values (fun i => D i w) (T w) k⟩
  have hv (n : ℕ) (w : Path Y M 3) : |v n w| ≤ K + L * n :=
    hf n w.1.1 (cylinder n w).2
  have hD (n : ℕ) (w : Path Y M 3) : |D n w| ≤ J :=
    hg n w.1.1 (cylinder n w).2
  let Flimit := fun w => v (T w) w - v 0 w
  let Glimit := fun w => ∑ i ∈ Finset.range (T w), D i w
  have hlimF : Tendsto (fun k => ∫ w, F k w ∂μ) atTop (𝓝 (∫ w, Flimit w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => 2*K + L * (T w : ℝ))
    · intro k
      exact (integrable_finsetSum _ (fun i _ => hFint i)).aestronglyMeasurable
    · exact (integrable_const _).add (hint.const_mul _)
    · intro k
      filter_upwards [hstop] with w hw
      rw [Real.norm_eq_abs,(hclip w hw k).1]
      have h := abs_sub_le (v (min k (T w)) w) 0 (v 0 w)
      simp only [sub_zero, zero_sub, abs_neg] at h
      have hmin : ((min k (T w) : ℕ) : ℝ) ≤ (T w : ℝ) :=
        Nat.cast_le.mpr (min_le_right k (T w))
      have hb0 := hv 0 w
      simp only [Nat.cast_zero,mul_zero,add_zero] at hb0
      linarith only [h,hv (min k (T w)) w,hb0,mul_le_mul_of_nonneg_left hmin hL]
    · filter_upwards [hstop] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (T w)] with k hk
      simp [Flimit,(hclip w hw k).1,min_eq_right hk]
  have hlimG : Tendsto (fun k => ∫ w, G k w ∂μ) atTop (𝓝 (∫ w, Glimit w ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun w => J * (T w : ℝ))
    · intro k
      exact (integrable_finsetSum _ (fun i _ => hGint i)).aestronglyMeasurable
    · exact hint.const_mul _
    · intro k
      filter_upwards [hstop] with w hw
      rw [Real.norm_eq_abs,(hclip w hw k).2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ Finset.range (min k (T w)), J := Finset.sum_le_sum fun i _ => hD i w
        _ = J * (min k (T w) : ℝ) := by simp [mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right k (T w)) hJ
    · filter_upwards [hstop] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (T w)] with k hk
      simp [Glimit,(hclip w hw k).2,min_eq_right hk]
  have heq : (∫ w, Flimit w ∂μ) = ∫ w, Glimit w ∂μ :=
    tendsto_nhds_unique hlimF (hlimG.congr (fun k => (hFG k).symm))
  have hterm (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      v (T w) w = f (terminal W d a) := by
    obtain ⟨hr,hc⟩ : reaches d w a.1 ∧ cylinder a.1 w = a.2 := ha
    have htime : T w = a.1 := timeIndex_eq_of_reaches hr
    unfold v pathRho
    rw [htime]
    change f (rho W d a.1 (cylinder a.1 w).1.1 (cylinder a.1 w).2) = _
    rw [hc]
    rfl
  have hsum (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      Glimit w = stopped W d (fun p P => change p P f) a := by
    obtain ⟨hr,hc⟩ : reaches d w a.1 ∧ cylinder a.1 w = a.2 := ha
    unfold Glimit
    rw [show T w = a.1 from timeIndex_eq_of_reaches hr, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold D pathRho pathRows
    have hu : w.1.1 = seedAt a := congrArg (fun q => q.1.1) hc
    rw [hu, ← take_cylinder i.isLt.le, hc]
    rfl
  have htransferF := transfer_terminal_integral hμ hstop hterm
  have hFterm : integrable W d (fun a => f (terminal W d a)) := by
    unfold integrable
    have hsum := (hd.2.2.1.summable.mul_right K).add (hd.2.2.2.mul_left L)
    refine Summable.of_norm_bounded hsum fun a => ?_
    have hh := mass_nonneg hw.2.2 hd a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
    calc
      _ ≤ mass W d a * (K + L * (τ a : ℝ)) :=
        mul_le_mul_of_nonneg_left (hf a.1 (seedAt a) a.2.2) hh
      _ = _ := by ring
  have hvterm : Integrable (fun w => v (T w) w) μ := htransferF.1.mpr (by
    unfold integrable at hFterm
    have hn (a : Atom Y M 3) : ‖mass W d a * f (terminal W d a)‖ =
        mass W d a * |f (terminal W d a)| := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mass_nonneg hw.2.2 hd a)]
    simpa only [hn] using hFterm.norm)
  have htransferG := transfer_terminal_integral hμ hstop hsum
  have hgterm : Integrable Glimit μ := by
    apply htransferG.1.mpr
    apply integrable_of_time_bound hw.2.2 hd (K := J)
    intro a
    rw [abs_abs]
    unfold stopped
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcell (i : Fin a.1) :
        |change (rho W d i.val (seedAt a) (take i.isLt.le a.2.2))
          (fun m => W (d.enc i.val (seedAt a,m) (take i.isLt.le a.2.2))) f| ≤ J := by
      let w : Path Y M 3 := (a.2.1, fun n => if h : n < a.1 then a.2.2 ⟨n,h⟩
        else Classical.choice hw.2.1)
      have hprefix : (cylinder i.val w).2 = take i.isLt.le a.2.2 := by
        funext j
        simp [cylinder,w,take,j.isLt.trans i.isLt]
        rfl
      have hh := hD i.val w
      change |change (rho W d i.val (seedAt a) (cylinder i.val w).2)
        (fun m => W (d.enc i.val (seedAt a,m) (cylinder i.val w).2)) f| ≤ J at hh
      rwa [hprefix] at hh
    exact (Finset.sum_le_sum fun i _ => hcell i).trans_eq (by simp [τ])
  unfold Flimit at heq
  have hzero : (fun w => v 0 w) = fun _ => f (uniformPMF (Fin M)) := by
    funext w
    simp only [v,pathRho,initial_rho hd.1]
  have hvzero : Integrable (fun w => v 0 w) μ := hzero.symm ▸ integrable_const _
  rw [integral_sub hvterm hvzero,hzero,htransferF.2 hvterm,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,htransferG.2 hgterm] at heq
  exact ⟨hFterm,heq⟩

/-- Optional stopping for bounded posterior statistics on the model's path law. -/
theorem stopped_posterior_drift (hw : dmc W) (hd : regular W d)
    (f : (Fin M → ℝ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ p : Fin M → ℝ, IsPMF p → |f p| ≤ K) :
    avg W d (fun a => f (terminal W d a)) - f (uniformPMF (Fin M)) =
      accumulated W d (fun p P => change p P f) := by
  refine (stopped_posterior_drift_of_growth hw hd f (K := K) (L := 0) (J := 2*K)
    le_rfl (by positivity) ?_ ?_).2
  · intro n u y
    simpa using hf _ (rho_isPMF hw.2.2 hd n u y)
  · intro n u y
    let p := rho W d n u y
    let P := rowsAt W d n u y
    have hp : IsPMF p := rho_isPMF hw.2.2 hd n u y
    have hP : IsChannel P := fun m => hw.2.2 _
    have ho := outDist_isPMF hp hP
    have hh : |updateAvg p P f| ≤ K := by
      unfold updateAvg expect
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ y, K * outDist p P y := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (ho.nonneg z)]
          exact mul_le_mul_of_nonneg_right (hf _ (posterior_isChannel hp hP z)) (ho.nonneg z)
        _ = K := by rw [← Finset.mul_sum,ho.sum_eq_one,mul_one]
    change |updateAvg p P f - f p| ≤ 2*K
    have hs := abs_sub_le (updateAvg p P f) 0 (f p)
    simp only [sub_zero,zero_sub,abs_neg] at hs
    linarith [hf p hp]

end MeasurablePaths

/-- A uniform bound on an action statistic controls the stopped sum by the time moment. -/
theorem integrable_stopped_of_bound {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hw : IsChannel W) (hd : regular W d)
    {g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ} {K : ℝ}
    (hg : ∀ p : Fin M → ℝ, IsPMF p → ∀ x : Fin M → X, |g p (W ∘ x)| ≤ K) :
    integrable W d (stopped W d g) := by
  apply integrable_of_time_bound hw hd (K := K)
  intro a
  unfold stopped
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin a.1, K := Finset.sum_le_sum fun i _ =>
      hg _ (rho_isPMF hw hd i.val (seedAt a) (take i.isLt.le a.2.2)) _
    _ = _ := by simp [τ]

theorem accumulated_le_mul_mean (hw : IsChannel W) (hd : regular W d)
    {g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ} {K : ℝ}
    (hg : ∀ p : Fin M → ℝ, IsPMF p → ∀ x : Fin M → X, |g p (W ∘ x)| ≤ K) :
    accumulated W d g ≤ K * mean W d := by
  unfold accumulated mean avg
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro a
    rw [← mul_assoc, mul_comm K (mass W d a), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg hw hd a)
    unfold stopped
    calc
      _ ≤ ∑ _ : Fin a.1, K := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (hg _ (rho_isPMF hw hd i.val (seedAt a) (take i.isLt.le a.2.2)) _)
      _ = _ := by simp [τ,mul_comm]
  · exact integrable_stopped_of_bound hw hd hg
  · exact hd.2.2.2.mul_left K


theorem accumulated_le_mul_mean_of_le {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hw : IsChannel W) (hd : regular W d)
    {g : (Fin M → ℝ) → (Fin M → Y → ℝ) → ℝ} {K : ℝ}
    (hint : integrable W d (stopped W d g))
    (hg : ∀ p : Fin M → ℝ, IsPMF p → ∀ x : Fin M → X, g p (W ∘ x) ≤ K) :
    accumulated W d g ≤ K * mean W d := by
  unfold accumulated mean avg
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hint (hd.2.2.2.mul_left K)
  intro a
  rw [← mul_assoc, mul_comm K (mass W d a), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg hw hd a)
  unfold stopped
  calc
    _ ≤ ∑ _ : Fin a.1, K := Finset.sum_le_sum fun i _ =>
      hg _ (rho_isPMF hw hd i.val (seedAt a) (take i.isLt.le a.2.2)) _
    _ = _ := by simp [τ,mul_comm]

end VLF
