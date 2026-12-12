module

public import VLFProof.FanoProofs
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public noncomputable section

open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem exists_pos_of_isPMF {A : Type} [Fintype A] {p : A → ℝ} (hp : IsPMF p) :
    ∃ a, 0 < p a := by
  by_contra! h
  have hz : ∀ a, p a = 0 := fun a => le_antisymm (h a) (hp.nonneg a)
  simpa [hz] using hp.sum_eq_one

theorem positive_powerSum {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p) (α : ℝ) :
    0 < ∑ m, (p m) ^ α := by
  obtain ⟨i,hi⟩ := exists_pos_of_isPMF hp
  exact (rpow_pos_of_pos hi α).trans_le
    (Finset.single_le_sum (fun j _ => rpow_nonneg (hp.nonneg j) _) (Finset.mem_univ i))

theorem renyi_uniform {M : ℕ} (hM : 0 < M) {α : ℝ} (hα : 1 < α) :
    renyi α (uniformPMF (Fin M)) = log M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : 0 < ((1 / (M : ℝ)) ^ α) := rpow_pos_of_pos (by positivity) _
  unfold renyi uniformPMF
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [log_mul hm.ne' hpow.ne', log_rpow (by positivity), log_div (by norm_num) hm.ne', log_one]
  apply (div_eq_iff (by linarith : 1-α ≠ 0)).mpr
  ring

theorem renyi_bounds {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p) {α : ℝ} (hα : 1 < α) :
    0 ≤ renyi α p ∧ renyi α p ≤ log M := by
  obtain ⟨i,hi⟩ := exists_pos_of_isPMF hp
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M from i.isLt.pos)
  have hsum := positive_powerSum hp α
  have hle : (∑ m, (p m)^α) ≤ 1 := by
    rw [← hp.sum_eq_one]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : p i = 0
    · rw [hi,zero_rpow (by linarith : α ≠ 0)]
    · have h := rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (hp.nonneg i) (Ne.symm hi))
        (hp.le_one i) hα.le
      simpa using h
  have hconv := convexOn_rpow (show 1 ≤ α from hα.le)
  have hJ := hconv.map_sum_le (t := (Finset.univ : Finset (Fin M)))
    (w := fun _ => (1 : ℝ) / M) (p := p) (by intros; positivity)
    (by simp [hm.ne']) (fun i _ => hp.nonneg i)
  have hlow : (1/(M : ℝ))^α ≤ (∑ m, (p m)^α) / M := by
    simp only [smul_eq_mul,← Finset.mul_sum,hp.sum_eq_one,mul_one] at hJ
    simpa [div_eq_mul_inv,mul_comm] using hJ
  have hlow' : (M : ℝ) * (1/(M : ℝ))^α ≤ ∑ m, (p m)^α := by
    simpa [mul_comm] using (le_div_iff₀ hm).mp hlow
  have hlog : (1-α) * log M ≤ log (∑ m, (p m)^α) := by
    have h := log_le_log (mul_pos hm (rpow_pos_of_pos (by positivity) _)) hlow'
    rw [log_mul hm.ne' (rpow_pos_of_pos (by positivity) α).ne',
      log_rpow (by positivity), log_div (by norm_num) hm.ne',log_one] at h
    nlinarith only [h]
  refine ⟨div_nonneg_of_nonpos (log_nonpos hsum.le hle) (by linarith),?_⟩
  exact (div_le_iff_of_neg (by linarith : 1-α < 0)).mpr (by simpa [mul_comm] using hlog)

theorem sibson_root_sum_pos {W : X → Y → ℝ} (hw : IsChannel W) {p : X → ℝ}
    (hp : IsPMF p) {α : ℝ} (_hα : 0 < α) : 0 < ∑ y, sibsonRoot W α p y := by
  obtain ⟨x,hx⟩ := exists_pos_of_isPMF hp
  obtain ⟨y,hy⟩ := exists_pos_of_isPMF (hw x)
  have h : 0 < ∑ z, p z * (W z y)^α :=
    (mul_pos hx (rpow_pos_of_pos hy α)).trans_le
      (Finset.single_le_sum (fun z _ => mul_nonneg (hp.nonneg z)
        (rpow_nonneg ((hw z).nonneg y) _)) (Finset.mem_univ x))
  apply (rpow_pos_of_pos h (1/α)).trans_le
  exact Finset.single_le_sum (f := sibsonRoot W α p) (fun t _ =>
    rpow_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hp.nonneg z)
      (rpow_nonneg ((hw z).nonneg t) _)) _) (Finset.mem_univ y)

theorem sibsonMaximum_proof (W : X → Y → ℝ) : sibsonMaximum W := by
  intro hw α hα
  let := hw.1
  let P := {p : X → ℝ | IsPMF p}
  have hα' : 0 < α := by linarith
  have hcont : ContinuousOn (sibson W α) P := by
    unfold sibson
    apply ContinuousOn.const_mul
    apply ContinuousOn.log
    · refine (continuous_finsetSum _ (fun y _ => ?_)).continuousOn
      unfold sibsonRoot
      exact (continuous_rpow_const (div_nonneg zero_le_one hα'.le)).comp
        (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const)
    · exact fun p hp => (sibson_root_sum_pos hw.2.2 hp hα').ne'
  obtain ⟨p,hp,hmax⟩ := isCompact_setOf_isPMF.exists_isMaxOn
    ⟨uniformPMF X,uniformPMF_isPMF⟩ hcont
  have hgreat : IsGreatest {z : ℝ | ∃ p, IsPMF p ∧ sibson W α p = z} (sibson W α p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro z ⟨q,hq,rfl⟩
    exact hmax hq
  unfold sibsonCapacity
  rw [hgreat.csSup_eq]
  exact hgreat


/-- The stopped Rényi bound is obtained by summing the one-use bound in Appendix B. -/
theorem stoppedRenyi_of_oneStep (W : X → Y → ℝ) (hstep : oneStepRenyi W) : stoppedRenyi W := by
  intro hw M d hd α hα
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hM : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hd.1)
  have hf (p : Fin M → ℝ) (hp : IsPMF p) : |renyi α p| ≤ log (M : ℝ) := by
    rw [abs_of_nonneg (renyi_bounds hp hα).1]
    exact (renyi_bounds hp hα).2
  let g := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => -change p P (renyi α)
  have hg (p : Fin M → ℝ) (hp : IsPMF p) (x : Fin M → X) : |g p (W ∘ x)| ≤ 2*log (M : ℝ) := by
    let P := W ∘ x
    have hP : IsChannel P := fun m => hw.2.2 (x m)
    have hq := outDist_isPMF hp hP
    have hh : |updateAvg p P (renyi α)| ≤ log (M : ℝ) := by
      unfold updateAvg expect
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ y, log (M : ℝ) * outDist p P y := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul,abs_of_nonneg (hq.nonneg y)]
          exact mul_le_mul_of_nonneg_right (hf _ (posterior_isChannel hp hP y)) (hq.nonneg y)
        _ = _ := by rw [← Finset.mul_sum,hq.sum_eq_one,mul_one]
    change |- (updateAvg p P (renyi α) - renyi α p)| ≤ _
    have htri := abs_sub_le (updateAvg p P (renyi α)) 0 (renyi α p)
    simp only [abs_neg,sub_zero,zero_sub] at htri ⊢
    linarith only [htri,hh,hf p hp]
  have hsum := stopped_posterior_drift hw hd (renyi α) hM hf
  rw [renyi_uniform hd.1 hα] at hsum
  have hn (a : Atom Y M 3) :
      stopped W d (fun p P => change p P (renyi α)) a = -stopped W d g a := by
    unfold stopped
    rw [← Finset.sum_neg_distrib]
    simp [g]
  unfold accumulated avg at hsum
  simp_rw [hn,mul_neg,tsum_neg] at hsum
  have hle := accumulated_le_mul_mean_of_le hw.2.2 hd
    (integrable_stopped_of_bound hw.2.2 hd hg)
    (K := sibsonCapacity W α) (fun p hp x => (hstep hw M p x α hp hα).2.2.2.2)
  change log (M : ℝ) - terminalR W d α ≤ _
  have hsum' : terminalR W d α - log M = -accumulated W d g := hsum
  linarith only [hsum',hle]


theorem tilt_isPMF {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p) (α : ℝ) :
    IsPMF (tilt α p) := by
  have h := positive_powerSum hp α
  refine ⟨fun i => div_nonneg (rpow_nonneg (hp.nonneg i) _) h.le, ?_⟩
  unfold tilt
  rw [← Finset.sum_div,div_self h.ne']

/-- The sum in the Sibson kernel is obtained by grouping the tilted message law by input. -/
theorem tilted_row_sum {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ} (W : X → Y → ℝ) (x : Fin M → X)
    {p : Fin M → ℝ} (hp : IsPMF p) (α : ℝ) (y : Y) :
    (∑ i, (p i)^α * (W (x i) y)^α) =
      (∑ i, (p i)^α) * ∑ z, InfoTheory.dist (tilt α p) x z * (W z y)^α := by
  rw [show (∑ z, InfoTheory.dist (tilt α p) x z * (W z y)^α) =
      ∑ i, tilt α p i * (W (x i) y)^α from sum_dist_mul (tilt α p) x (fun z => (W z y)^α)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold tilt
  field_simp [(positive_powerSum hp α).ne']

/-- The unnormalised power sum after observing y, as in (227) of Appendix B. -/
theorem renyi_bayes_power {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p) {W : X → Y → ℝ}
    (hw : IsChannel W) (x : Fin M → X) (α : ℝ) (y : Y)
    (hq : 0 < outDist p (W ∘ x) y) :
    (∑ i, posterior p (W ∘ x) y i ^ α) =
      (∑ i, (p i)^α) *
        (∑ z, InfoTheory.dist (tilt α p) x z * (W z y)^α) / (outDist p (W ∘ x) y)^α := by
  have hp' (i : Fin M) : posterior p (W ∘ x) y i =
      p i * W (x i) y / outDist p (W ∘ x) y := ite_eq_right hq.ne'
  calc
    _ = ∑ i, ((p i)^α * (W (x i) y)^α) / (outDist p (W ∘ x) y)^α := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hp',div_rpow (mul_nonneg (hp.nonneg i) ((hw (x i)).nonneg y)) hq.le,
        mul_rpow (hp.nonneg i) ((hw (x i)).nonneg y)]
    _ = _ := by rw [← Finset.sum_div, tilted_row_sum W x hp]


/-- The root weights are positive wherever the next-output marginal has positive mass. -/
theorem sibson_tilt_support {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p) {W : X → Y → ℝ}
    (hw : IsChannel W) (x : Fin M → X) {α : ℝ} (_hα : 0 < α) (y : Y)
    (hq : 0 < outDist p (W ∘ x) y) :
    0 < sibsonRoot W α (InfoTheory.dist (tilt α p) x) y := by
  have hpost : IsPMF (posterior p (W ∘ x) y) :=
    posterior_isChannel hp (fun i => hw (x i)) y
  have hpow : 0 < ∑ i, posterior p (W ∘ x) y i ^ α := positive_powerSum hpost α
  rw [renyi_bayes_power hp hw x α y hq] at hpow
  have hA := positive_powerSum hp α
  have hB := rpow_pos_of_pos hq α
  have hC := (lt_div_iff₀ hB).mp hpow
  exact rpow_pos_of_pos (pos_of_mul_pos_right (by simpa only [zero_mul] using hC) hA.le) _

/-- On the support of the next observation, its posterior entropy change is a log ratio. -/
theorem renyi_posterior_difference {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p)
    {W : X → Y → ℝ} (hw : IsChannel W) (x : Fin M → X) {α : ℝ} (hα : 1 < α) (y : Y)
    (hq : 0 < outDist p (W ∘ x) y) :
    renyi α p - renyi α (posterior p (W ∘ x) y) =
      α / (α-1) * log (sibsonRoot W α (InfoTheory.dist (tilt α p) x) y / outDist p (W ∘ x) y) := by
  let t := ∑ z, InfoTheory.dist (tilt α p) x z * (W z y)^α
  let A := ∑ i, (p i)^α
  let q := outDist p (W ∘ x) y
  have hA : 0 < A := positive_powerSum hp α
  have hpost := posterior_isChannel hp (fun i => hw (x i)) y
  have hpow : 0 < ∑ i, posterior p (W ∘ x) y i ^ α := positive_powerSum hpost α
  rw [renyi_bayes_power hp hw x α y hq] at hpow
  have hB : 0 < q^α := rpow_pos_of_pos hq α
  have hC := (lt_div_iff₀ hB).mp hpow
  have ht : 0 < t := pos_of_mul_pos_right (by simpa only [zero_mul] using hC) hA.le
  unfold renyi
  rw [renyi_bayes_power hp hw x α y hq]
  change log A / (1-α) - log (A*t/q^α) / (1-α) = α / (α-1) * log (t^(1/α) / q)
  rw [log_div (mul_pos hA ht).ne' hB.ne', log_mul hA.ne' ht.ne', log_rpow hq,
    log_div (rpow_pos_of_pos ht _).ne' hq.ne', log_rpow ht]
  field_simp [show α ≠ 0 by linarith,show 1-α ≠ 0 by linarith,show α-1 ≠ 0 by linarith]
  ring


theorem oneStepRenyi_proof (W : X → Y → ℝ) : oneStepRenyi W := by
  intro hw M p x α hp hα
  dsimp only
  let P := W ∘ x
  let q := outDist p P
  let a := InfoTheory.dist (tilt α p) x
  let z := sibsonRoot W α a
  let Z := ∑ y, z y
  let b := normalizedRoot W α a
  let c := α/(α-1)
  have hα₀ : 0 < α := by linarith
  have hP : IsChannel P := fun m => hw.2.2 (x m)
  have hq : IsPMF q := outDist_isPMF hp hP
  have ha : IsPMF a := (tilt_isPMF hp α).dist x
  have hZ : 0 < Z := sibson_root_sum_pos hw.2.2 ha hα₀
  have hz (y : Y) : 0 ≤ z y :=
    rpow_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (ha.nonneg t)
      (rpow_nonneg ((hw.2.2 t).nonneg y) _)) _
  have hb : IsPMF b := by
    refine ⟨fun y => div_nonneg (hz y) hZ.le, ?_⟩
    change (∑ y, z y / Z) = 1
    rw [← Finset.sum_div, div_self hZ.ne']
  have habs : AbsCont q b := by
    intro y hy
    by_contra hn
    have hzpos := sibson_tilt_support hp hw.2.2 x hα₀ y
      (lt_of_le_of_ne (hq.nonneg y) (Ne.symm hn))
    exact (div_pos hzpos hZ).ne' hy
  have heq : -change p P (renyi α) = sibson W α a - c * relEntropyReal q b := by
    calc
      _ = ∑ y, (renyi α p - renyi α (posterior p P y)) * q y := by
        unfold change updateAvg expect
        simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum (a := renyi α p),hq.sum_eq_one,mul_one,neg_sub]
        rfl
      _ = ∑ y, (c * (log Z - log (q y/b y))) * q y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rcases eq_or_lt_of_le (hq.nonneg y) with h | h
        · rw [← h,mul_zero,mul_zero]
        · have hz' : 0 < z y := sibson_tilt_support hp hw.2.2 x hα₀ y h
          have hb' : 0 < b y := div_pos hz' hZ
          have hd := renyi_posterior_difference hp hw.2.2 x hα y h
          change renyi α p - renyi α (posterior p P y) = c * log (z y / q y) at hd
          rw [hd]
          have hbdef : b y = z y / Z := rfl
          rw [log_div hz'.ne' h.ne', log_div h.ne' hb'.ne', hbdef, log_div hz'.ne' hZ.ne']
          ring
      _ = c * (∑ y, (log Z - log (q y/b y)) * q y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
        change c * (∑ y, (log Z - log (q y / b y)) * q y) =
          c * log Z - c * ∑ y, q y * log (q y / b y)
        simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum (a := log Z),
          hq.sum_eq_one,mul_one, mul_comm (log (_ / _)) (_ : ℝ)]
        ring
  refine ⟨ha,hb,habs,heq,?_⟩
  rw [heq]
  have hle : sibson W α a ≤ sibsonCapacity W α :=
    (sibsonMaximum_proof W hw α hα).2 ⟨a,ha,rfl⟩
  exact (sub_le_self _ (mul_nonneg (div_nonneg hα₀.le (by linarith)) (relEntropyReal_nonneg hq hb habs))).trans hle

theorem stoppedRenyi_proof (W : X → Y → ℝ) : stoppedRenyi W :=
  stoppedRenyi_of_oneStep W (oneStepRenyi_proof W)

end VLF
