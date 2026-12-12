module

public import VLFProof.AchDesignProofs
public import VLFProof.SeedMixtureProofs
public import VLFProof.PaddedFanoProofs
public import VLFProof.TerminalPotentialProofs

import all VLFProof.PaddedFanoProofs

/-! Domain checks for (74)–(80), (94)–(95), Appendix A and Appendix B.
All maxima are attained. An atom on which an information density is used
has a strictly positive numerator and denominator. -/
@[expose] public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF.Domain

/-- The second moment in Appendix A is divided by a positive mean. The
essential supremum is the maximum over atoms with strictly positive mass. -/
def overshootDomain {Ω : Type} [Fintype Ω] (q Z : Ω → ℝ) : Prop :=
  0 < expect q Z ∧
  0 < expect q (fun i => (max (Z i) 0)^2) ∧
  IsGreatest {z : ℝ | ∃ i, 0 < q i ∧ Z i = z} (sSup {z : ℝ | ∃ i, 0 < q i ∧ Z i = z}) ∧
  ∃ i, 0 < q i ∧ 0 < Ach.overshoot q Z ∧ Ach.overshoot q Z ≤ Z i ∧
    ∀ j, 0 < q j → Z j ≤ Z i

theorem overshoot_domain {Ω : Type} [Fintype Ω] {q Z : Ω → ℝ} (hq : IsPMF q)
    (hμ : 0 < expect q Z) : overshootDomain q Z := by
  let A := {z : ℝ | ∃ i, 0 < q i ∧ Z i = z}
  have hf : A.Finite := (Set.finite_range Z).subset (by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨i,rfl⟩)
  obtain ⟨j,hj,hz⟩ : ∃ j, 0 < q j ∧ 0 < Z j := by
    by_contra! h
    apply (not_le_of_gt hμ)
    unfold expect
    apply Finset.sum_nonpos
    intro j _
    rcases eq_or_lt_of_le (hq.nonneg j) with he | he
    · rw [← he,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (h j he) he.le
  have hg : IsGreatest A (sSup A) :=
    (show A.Nonempty from ⟨Z j,j,hj,rfl⟩).isGreatest_csSup hf
  have htop : 0 < sSup A := hz.trans_le (hg.2 ⟨j,hj,rfl⟩)
  have hm : 0 < expect q (fun i => (max (Z i) 0)^2) := by
    have hp := hz.trans_le (le_max_left (Z j) 0)
    exact (mul_pos (sq_pos_of_pos hp) hj).trans_le
      (Finset.single_le_sum (f := fun i => (max (Z i) 0)^2 * q i)
        (fun i _ => mul_nonneg (sq_nonneg _) (hq.nonneg i)) (Finset.mem_univ j))
  obtain ⟨i,hi,he⟩ := hg.1
  refine ⟨hμ,hm,hg,i,hi,lt_min (div_pos hm hμ) htop,?_,?_⟩
  · rw [he]
    exact min_le_right _ _
  · intro k hk
    rw [he]
    exact hg.2 ⟨k,hk,rfl⟩

variable {X Y : Type} [Fintype Y] {M S : ℕ} {W : X → Y → ℝ}

/-- The error summand is dominated by the conditional terminal mass even
for a seed of weight zero. Time is asserted only for positive-weight seeds. -/
theorem positive_seed_series (hw : dmc W) {d : Scheme X Y M S} (hd : regular W d)
    {u : Fin S} (hu : 0 < d.seed u) :
    HasSum (fixedSeedMass W d u) 1 ∧
    HasSum (fun a : SeedHistory Y M => fixedSeedMass W d u a * (a.1:ℝ))
      (seedPerformance W d u).1 ∧
    HasSum (fun a : SeedHistory Y M => fixedSeedMass W d u a *
      flag (d.dec a.1 u a.2.2 ≠ a.2.1)) (seedPerformance W d u).2 := by
  have hs := (fixedSeedMass_summable_le_one (d := d) hw hd.1 u).1
  have hE : Summable (fun a : SeedHistory Y M => fixedSeedMass W d u a *
      flag (d.dec a.1 u a.2.2 ≠ a.2.1)) := by
    apply Summable.of_norm_bounded hs
    intro a
    have h := fixedSeedMass_nonneg (d := d) hw.2.2 hd.1 u a
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h (flag_nonneg _))]
    exact mul_le_of_le_one_right h (flag_le_one _)
  exact ⟨hs.hasSum_iff.mpr (positive_seed_terminalMass_eq_one hw hd u hu),
    (positive_seed_time_summable hd u hu).hasSum,hE.hasSum⟩

/-- The case M=1 requires no expression involving log(M−1). -/
theorem singleton_fano (hw : dmc W) {d : Code X Y 1} (hd : regular W d) :
    error W d = 0 ∧ terminalH W d = 0 ∧ Padded.decisionH W d = 0 ∧
      terminalH W d ≤ binEntropy (error W d) := by
  have he : error W d = 0 := by
    simp [error,prob,avg,flag,show ∀ a, estimate d a = msg a from fun _ => Subsingleton.elim _ _]
  have ht : terminalH W d = 0 := by
    have h (a : Atom Y 1 3) : entropy (terminal W d a) = 0 := by
      have hp : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hd _ _ _
      exact le_antisymm (by simpa using entropy_le_log_card hp) (entropy_nonneg hp)
    simp [terminalH,avg,h]
  have hg : Padded.decisionH W d = 0 := by
    unfold Padded.decisionH
    have hJ := Padded.decisionJoint_isPMF hw hd
    apply le_antisymm
    · have h := condEntropy_le_entropy hJ Prod.fst Prod.snd
      have hb := entropy_le_log_card (hJ.dist Prod.fst)
      exact h.trans (by simpa [entropyRV] using hb)
    · exact condEntropy_nonneg hJ Prod.fst Prod.snd
  exact ⟨he,ht,hg,ht.le.trans (binEntropy_nonneg he.ge (he.le.trans zero_le_one))⟩

/-- A Rényi divergence at a dominating center has a strictly positive
logarithm argument even when the channel has impossible outputs. -/
theorem renyiD_normalizer_pos {p q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hac : AbsCont p q) {s : ℝ} (hs : 0 < s) :
    0 < s ∧ 0 < ∑ y, if 0 < q y then (p y)^(1+s) * (q y)^(-s) else 0 := by
  obtain ⟨y,hy⟩ := exists_pos_of_isPMF hp
  have hq' := lt_of_le_of_ne (hq.nonneg y) (fun h => hy.ne' (hac y h.symm))
  refine ⟨hs,lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun y => if 0 < q y then (p y)^(1+s) * (q y)^(-s) else 0)
    (fun i _ => ?_) (Finset.mem_univ y))⟩
  · rw [ite_eq_left hq']
    exact mul_pos (rpow_pos_of_pos hy _) (rpow_pos_of_pos hq' _)
  · split
    · exact mul_nonneg (rpow_nonneg (hp.nonneg i) _) (rpow_nonneg (hq.nonneg i) _)
    · exact le_rfl

theorem posterior_power_domain {p : Fin M → ℝ} (hp : IsPMF p) {α : ℝ} (hα : 1 < α) :
    0 < α ∧ 0 < α-1 ∧ 1-α < 0 ∧ 0 < ∑ m, (p m)^α ∧
    IsPMF (tilt α p) ∧ 0 ≤ renyi α p ∧ renyi α p ≤ log M :=
  ⟨zero_lt_one.trans hα,sub_pos.mpr hα,sub_neg.mpr hα,positive_powerSum hp α,
    tilt_isPMF hp α,renyi_bounds hp hα⟩

variable [Fintype X]

theorem bCh_attained (hw : dmc W) {p : X → ℝ} (hp : optimal W p) :
    (∀ x y, 0 < W x y → 0 < outDist p W y ∧ 0 < W x y / outDist p W y) ∧
    0 ≤ bCh W p ∧
    IsGreatest {b : ℝ | ∃ x y z, 0 < W x y ∧ 0 < W x z ∧
      b = density W p x y - density W p x z} (bCh W p) := by
  let A := {b : ℝ | ∃ x y z, 0 < W x y ∧ 0 < W x z ∧
    b = density W p x y - density W p x z}
  have hf : A.Finite := by
    apply (Set.finite_range (fun t : X × Y × Y =>
      density W p t.1 t.2.1 - density W p t.1 t.2.2)).subset
    rintro b ⟨x,y,z,_,_,rfl⟩
    exact ⟨(x,y,z),rfl⟩
  obtain ⟨x⟩ := hw.1
  obtain ⟨y,hy⟩ := exists_pos_of_isPMF (hw.2.2 x)
  have hz : (0:ℝ) ∈ A := ⟨x,y,y,hy,hy,(sub_self _).symm⟩
  have hg := (show A.Nonempty from ⟨0,hz⟩).isGreatest_csSup hf
  refine ⟨?_,hg.2 hz,hg⟩
  intro i j h
  have ha := (relEntropy_le_capacity hp.1 hw.2.2 hp.2 i).1
  have hq : 0 < outDist p W j := lt_of_le_of_ne ((outDist_isPMF hp.1 hw.2.2).nonneg j)
    (fun he => h.ne' (ha j he.symm))
  exact ⟨hq, div_pos h hq⟩

/-- The Sibson capacity is an attained real maximum. Jensen gives a
normalizing sum at least one for each candidate input. -/
theorem sibson_domain (hw : dmc W) {α : ℝ} (hα : 1 < α) :
    IsGreatest {t : ℝ | ∃ p, IsPMF p ∧ sibson W α p = t} (sibsonCapacity W α) ∧
    ∀ p, IsPMF p → 1 ≤ ∑ y, sibsonRoot W α p y ∧
      0 ≤ sibson W α p ∧ sibson W α p ≤ sibsonCapacity W α := by
  have hg := sibsonMaximum_proof W hw α hα
  refine ⟨hg,?_⟩
  intro p hp
  have hpos := zero_lt_one.trans hα
  have hq := outDist_isPMF hp hw.2.2
  have hsum : 1 ≤ ∑ y, sibsonRoot W α p y := by
    rw [← hq.sum_eq_one]
    refine Finset.sum_le_sum fun y _ => ?_
    have hh := (convexOn_rpow hα.le).map_sum_le (t := Finset.univ) (w := p)
      (p := fun x => W x y) (fun x _ => hp.nonneg x) hp.sum_eq_one
      (fun x _ => (hw.2.2 x).nonneg y)
    simp only [smul_eq_mul] at hh
    have h := rpow_le_rpow (rpow_nonneg (hq.nonneg y) α) hh (one_div_nonneg.mpr hpos.le)
    rwa [← rpow_mul (hq.nonneg y),mul_one_div_cancel hpos.ne',rpow_one] at h
  exact ⟨hsum,mul_nonneg (div_nonneg hpos.le (sub_nonneg.mpr hα.le)) (log_nonneg hsum),
    hg.2 ⟨p,hp,rfl⟩⟩

/-- All three overshoots in the Yavas–Tan input have positive means and
attained finite maxima, including the reverse confirmation direction. -/
theorem design_domains (hw : mainChannel W) {p : X → ℝ} {a r : X}
    (hd : Ach.design W p a r) :
    (∀ z, 0 < jointOf p W z → 0 < W z.1 z.2 / outDist p W z.2) ∧
    (∀ y, 0 < W a y → 0 < W a y / W r y) ∧
    (∀ y, 0 < W r y → 0 < W r y / W a y) ∧
    expect (jointOf p W) (Ach.communication W p) = capacity W ∧
    expect (W a) (Ach.confirmation W a r) = cOne W ∧
    expect (W r) (Ach.confirmation W r a) = relEntropyReal (W r) (W a) ∧
    overshootDomain (jointOf p W) (Ach.communication W p) ∧
    overshootDomain (W a) (Ach.confirmation W a r) ∧
    overshootDomain (W r) (Ach.confirmation W r a) := by
  let _ := hw.1.1
  let _ := hw.1.2.1
  have hW := hw.1.2.2
  obtain ⟨hgap,_,hf⟩ := Ach.designFacts_proof W hW hw.2.1 hw.2.2
  obtain ⟨hrev,hc,ha,hr⟩ := hf p a r hd
  have hc' : expect (jointOf p W) (Ach.communication W p) = capacity W := by
    simpa only [expect,mul_comm] using hc
  have ha' : expect (W a) (Ach.confirmation W a r) = cOne W := by
    simpa only [expect,mul_comm] using ha
  have hr' : expect (W r) (Ach.confirmation W r a) = relEntropyReal (W r) (W a) := by
    simpa only [expect,mul_comm] using hr
  have hsup := (finiteCOne_iff_sameSupport W).mp hw.2.2
  have hrati (i j : X) (y : Y) (hy : 0 < W i y) : 0 < W i y / W j y :=
    div_pos hy (lt_of_le_of_ne ((hW j).nonneg y) (fun h => hy.ne' (hsup i j y h.symm)))
  refine ⟨?_,hrati a r,hrati r a,hc',ha',hr',
    overshoot_domain (jointOf_isPMF hd.1 hW) (hc'.symm ▸ hw.2.1),
    overshoot_domain (hW a) (ha'.symm ▸ hw.2.1.trans hgap),
    overshoot_domain (hW r) (hr'.symm ▸ hrev)⟩
  intro z hz
  have hy : 0 < W z.1 z.2 := pos_of_mul_pos_right hz (hd.1.nonneg _)
  exact ((bCh_attained hw.1 (p := p) ⟨hd.1,hd.2.1⟩).1 z.1 z.2 hy).2

/-- No decoder on at least two messages has zero or unit error when
all channel rows have common support. No growth or rate assumption enters. -/
theorem actual_error_interior (hw : dmc W) (hf : finiteCOne W)
    {d : Code X Y M} (hd : regular W d) (hM : 2 ≤ M) :
    error W d ∈ Set.Ioo (0:ℝ) 1 := by
  let f := fun a => terminal W d a (estimate d a)
  have h (a : Atom Y M 3) : 0 < f a ∧ f a < 1 :=
    (((supportFacts_proof W hw).2 hf).2.2 M d hM hd a.1 (seedAt a) a.2.2).2 _
  have hc : integrable W d (fun _ => 1) := integrable_of_bounded hw.2.2 hd (K := 1) (by simp)
  have he : error W d = avg W d (fun a => 1-f a) := by
    simpa only [one_mul,error,prob,estimate,f] using
      (weighted_decoding_error hw.2.2 hd d.dec hc (fun _ _ _ => rfl))
  have hi : integrable W d f := integrable_of_bounded hw.2.2 hd (K := 1) (fun a => by
    rw [abs_of_pos (h a).1]
    exact (h a).2.le)
  obtain ⟨a,ha⟩ : ∃ a, 0 < mass W d a := by
    by_contra! hn
    have hz : ∀ a, mass W d a = 0 := fun a =>
      le_antisymm (hn a) (mass_nonneg hw.2.2 hd a)
    simpa only [hz,tsum_zero,zero_ne_one] using hd.2.2.1.tsum_eq
  have hpos : 0 < avg W d f :=
    (mul_pos ha (h a).1).trans_le (hi.le_tsum a fun b _ =>
      mul_nonneg (mass_nonneg hw.2.2 hd b) (h b).1.le)
  rw [he]
  refine ⟨?_,?_⟩
  · exact (mul_pos ha (sub_pos.mpr (h a).2)).trans_le
      ((terminal_integrable_sub hc hi).le_tsum a fun b _ =>
        mul_nonneg (mass_nonneg hw.2.2 hd b) (sub_nonneg.mpr (h b).2.le))
  · rw [terminal_avg_sub hc hi,terminal_avg_const hd]
    exact sub_lt_self _ hpos

end VLF.Domain
