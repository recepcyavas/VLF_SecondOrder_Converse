module

public import VLFProof.PosteriorProofs
public import VLFProof.StoppedDriftProofs
public import VLFProof.ConverseProofs
public import Mathlib.Analysis.Convex.Integral

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public noncomputable section

open InfoTheory MeasureTheory Real
open scoped Classical ENNReal

namespace VLF

variable {X Y : Type} [Fintype Y] {M : ℕ}

local instance : MeasurableSpace (Atom Y M 3) := ⊤
local instance : MeasurableSingletonClass (Atom Y M 3) := ⟨fun _ => trivial⟩

@[expose] def atomLaw (W : X → Y → ℝ) (d : Code X Y M) : Measure (Atom Y M 3) :=
  Measure.sum fun a => ENNReal.ofReal (mass W d a) • Measure.dirac a

theorem atomLaw_prob {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) : IsProbabilityMeasure (atomLaw W d) := by
  constructor
  unfold atomLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg hw hd) hd.2.2.1.summable,
    hd.2.2.1.tsum_eq, ENNReal.ofReal_one]

theorem atomLaw_integrable_iff {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) (f : Atom Y M 3 → ℝ) :
    Integrable f (atomLaw W d) ↔ Summable (fun a => mass W d a * |f a|) := by
  unfold atomLaw
  rw [integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (mass_nonneg hw hd _), Real.norm_eq_abs]

theorem atomLaw_integral {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) {f : Atom Y M 3 → ℝ} (hf : Integrable f (atomLaw W d)) :
    (∫ a, f a ∂atomLaw W d) = avg W d f := by
  have hf' := (atomLaw_integrable_iff hw hd f).1 hf
  have hs : Summable (fun a : Atom Y M 3 => (ENNReal.ofReal (mass W d a)).toReal * ‖f a‖) := by
    convert hf' using 1
    funext a
    rw [ENNReal.toReal_ofReal (mass_nonneg hw hd a),Real.norm_eq_abs]
  change (∫ a, f a ∂Measure.sum (fun a => ENNReal.ofReal (mass W d a) • Measure.dirac a)) = _
  rw [integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top) hs]
  refine tsum_congr fun a => ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mass_nonneg hw hd a)]

theorem atomLaw_integrable_bounded {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) {f : Atom Y M 3 → ℝ} (K : ℝ) (hf : ∀ a, |f a| ≤ K) :
    Integrable f (atomLaw W d) := by
  letI := atomLaw_prob hw hd
  exact Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable K
    (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hf a)

/-- Fano's inequality given a stopped observation, with the actual decoder error. -/
theorem terminalFano_proof {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) :
    terminalH W d ≤ binEntropy (error W d) + error W d * width M := by
  letI := atomLaw_prob hw hd
  let e := fun a : Atom Y M 3 => 1 - terminal W d a (estimate d a)
  have hp (a : Atom Y M 3) : IsPMF (terminal W d a) :=
    rho_isPMF hw hd a.1 (seedAt a) a.2.2
  have he (a : Atom Y M 3) : e a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((hp a).le_one _), sub_le_self _ ((hp a).nonneg _)⟩
  have herror : error W d = avg W d e := by
    have hi : integrable W d (fun _ => 1) := integrable_of_bounded hw hd (K := 1) (by simp)
    simpa [error,prob,e,estimate] using
      weighted_decoding_error hw hd d.dec hi (fun _ _ _ => rfl)
  have hie : Integrable e (atomLaw W d) := atomLaw_integrable_bounded hw hd 1 (fun a => by
    rw [abs_of_nonneg (he a).1]; exact (he a).2)
  have hib : Integrable (fun a => binEntropy (e a)) (atomLaw W d) :=
    atomLaw_integrable_bounded hw hd (log 2) (fun a => by
      rw [abs_of_nonneg (binEntropy_nonneg (he a).1 (he a).2)]
      exact binEntropy_le_log_two)
  have hiH : Integrable (fun a => entropy (terminal W d a)) (atomLaw W d) :=
    atomLaw_integrable_bounded hw hd (log M) (fun a => by
      rw [abs_of_nonneg (entropy_nonneg (hp a))]
      simpa using entropy_le_log_card (hp a))
  have hj := strictConcave_binEntropy.concaveOn.le_map_integral
    binEntropy_continuous.continuousOn isClosed_Icc (ae_of_all _ he) hie hib
  have hmono : (∫ a, entropy (terminal W d a) ∂atomLaw W d) ≤
      (∫ a, binEntropy (e a) + e a * width M ∂atomLaw W d) := by
    apply integral_mono hiH (hib.add (hie.mul_const _))
    intro a
    simpa [e,width] using fano_no_side_info (hp a) (estimate d a)
  rw [integral_add hib (hie.mul_const _),integral_mul_const,
    atomLaw_integral hw hd hie, ← herror] at hmono
  rw [atomLaw_integral hw hd hie,← herror] at hj
  exact (atomLaw_integral hw hd hiH ▸ hmono).trans (add_le_add_left hj _)


variable [Fintype X]

theorem stoppedShannon_proof (W : X → Y → ℝ) : stoppedShannon W := by
  intro hw M d hd
  letI : Nonempty (Fin M) := ⟨⟨0,hd.1⟩⟩
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  haveI : Nonempty X := hw.1
  have hm (p : Fin M → ℝ) (hp : IsPMF p) (x : Fin M → X) :
      |mutualInfoOf p (W ∘ x)| ≤ capacity W := by
    obtain ⟨_,_,h0,hc⟩ := oneStepShannon_proof W hw M p x hp
    simpa only [abs_of_nonneg h0] using hc
  have hstop := stopped_posterior_drift hw hd entropy
    (log_nonneg (by exact_mod_cast hd.1) : 0 ≤ log (M : ℝ)) (fun p hp => by
      rw [abs_of_nonneg (entropy_nonneg hp)]
      simpa using entropy_le_log_card hp)
  have hid : log (M : ℝ) - terminalH W d = accumulated W d mutualInfoOf := by
    rw [entropy_uniformPMF, Fintype.card_fin] at hstop
    have hneg (a : Atom Y M 3) :
        stopped W d (fun p P => change p P entropy) a = -stopped W d mutualInfoOf a := by
      unfold stopped
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      let y := take i.isLt.le a.2.2
      let p := rho W d i.val (seedAt a) y
      let x := fun m => d.enc i.val (seedAt a,m) y
      have hh := ((oneStepShannon_proof W hw M p x
        (rho_isPMF hw.2.2 hd i.val (seedAt a) y)).1)
      exact (neg_eq_iff_eq_neg.mp hh)
    unfold accumulated avg at hstop
    simp_rw [hneg, mul_neg, tsum_neg] at hstop
    unfold terminalH accumulated avg
    linarith
  have hfa := terminalFano_proof hw.2.2 hd
  refine ⟨integrable_stopped_of_bound hw.2.2 hd hm,hid,hfa,?_⟩
  have htime := accumulated_le_mul_mean hw.2.2 hd hm
  have hwidth : width M ≤ log M := by
    unfold width
    by_cases hh : M = 1
    · simp [hh]
    · have hmn := hd.1
      have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      exact log_le_log (sub_pos.mpr hM') (sub_le_self _ zero_le_one)
  have herror : 0 ≤ error W d := tsum_nonneg fun a =>
    mul_nonneg (mass_nonneg hw.2.2 hd a) (by
      by_cases he : estimate d a ≠ msg a <;> simp [flag,he])
  have hh := mul_le_mul_of_nonneg_left hwidth herror
  nlinarith only [hfa, htime, hid, hh]


/-- The stopped capacity deficit is the time budget at capacity less cumulative information. -/
theorem deficit_eq_capacity_mean_sub {W : X → Y → ℝ} (hw : dmc W) {d : Code X Y M}
    (hd : regular W d) :
    deficit W d = capacity W * mean W d - accumulated W d mutualInfoOf := by
  have hsum (a : Atom Y M 3) : stopped W d (fun p P => capacity W - mutualInfoOf p P) a =
      (τ a : ℝ) * capacity W - stopped W d mutualInfoOf a := by
    unfold stopped
    rw [Finset.sum_sub_distrib]
    simp [τ]
  unfold deficit accumulated avg mean
  change (∑' a, mass W d a * stopped W d (fun p P => capacity W - mutualInfoOf p P) a) =
    capacity W * (∑' a, mass W d a * (τ a : ℝ)) - ∑' a, mass W d a * stopped W d mutualInfoOf a
  simp_rw [hsum,mul_sub,← mul_assoc]
  have hi := (stoppedShannon_proof W hw M d hd).1
  rw [Summable.tsum_sub (hd.2.2.2.mul_right _) hi, tsum_mul_right, mul_comm]

theorem deficit_nonneg {W : X → Y → ℝ} (hw : dmc W) {d : Code X Y M}
    (hd : regular W d) : 0 ≤ deficit W d := by
  apply tsum_nonneg
  intro a
  refine mul_nonneg (mass_nonneg hw.2.2 hd a) (Finset.sum_nonneg fun i _ => ?_)
  exact sub_nonneg.mpr ((oneStepShannon_proof W hw M _ _
    (rho_isPMF hw.2.2 hd i.val (seedAt a) (take i.isLt.le a.2.2))).2.2.2)

theorem deficitIdentity_proof (W : X → Y → ℝ) : deficitIdentity W := by
  intro hw M d N e hd hM he
  have hC : 0 ≤ capacity W := by
    letI := hw.1
    exact capacity_nonneg hw.2.2
  have hreg := hd.2.2.1
  have ⟨_,hmreg,_,hme,hmp,hmle,_⟩ := mapOptimality_proof W hw M d hreg
  let eMap := error W (mapCode W d)
  have heMap : eMap ≤ e := by
    change error W (mapCode W d) ≤ e
    rw [hme,hmp]
    exact hmle.trans hd.2.2.2.2
  have heMap₀ : 0 ≤ eMap := by
    apply tsum_nonneg
    intro a
    refine mul_nonneg (mass_nonneg hw.2.2 hmreg a) ?_
    by_cases ha : estimate (mapCode W d) a ≠ msg a <;> simp [flag,ha]
  have hcut : e ∈ Set.Icc (0 : ℝ) (1 - 1/(M : ℝ)) := ⟨hd.2.1.1,he.le⟩
  have hMapCut : eMap ∈ Set.Icc (0 : ℝ) (1 - 1/(M : ℝ)) :=
    ⟨heMap₀,heMap.trans he.le⟩
  have hq := (qaryEntropy_strictMonoOn (show 2 ≤ M by omega)).monotoneOn
    hMapCut hcut heMap
  have hcast : (((M : ℤ) - 1 : ℤ) : ℝ) = (M : ℝ) - 1 := by push_cast; rfl
  have hf := terminalFano_proof hw.2.2 hmreg
  change terminalH W d ≤ binEntropy eMap + eMap * width M at hf
  have hsharp : terminalH W d ≤ binEntropy e + e * width M := by
    change qaryEntropy M eMap ≤ qaryEntropy M e at hq
    unfold qaryEntropy at hq
    rw [hcast] at hq
    unfold width at hf ⊢
    linarith
  have hmpos : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hwidth : width M ≤ log M :=
    log_le_log (sub_pos.mpr hmpos) (sub_le_self _ zero_le_one)
  have hslack : 0 ≤ binEntropy e + e * log M - terminalH W d :=
    sub_nonneg.mpr (hsharp.trans (add_le_add_right (mul_le_mul_of_nonneg_left hwidth hcut.1) _))
  have hdef := deficit_nonneg hw hreg
  have heq := (stoppedShannon_proof W hw M d hreg).2.1
  have hid := deficit_eq_capacity_mean_sub hw hreg
  have hfinal : fanoDeficit W N M e =
      capacity W * (N - mean W d) + deficit W d + (binEntropy e + e * log M - terminalH W d) := by
    unfold fanoDeficit
    nlinarith only [heq,hid]
  exact ⟨hfinal,hslack,hdef, by
    linarith only [hfinal,hslack,mul_nonneg hC (sub_nonneg.mpr hd.2.2.2.1)]⟩

theorem operationalMaximum_proof (W : X → Y → ℝ) : operationalMaximum W :=
  operationalMaximum_of_stoppedShannon W (stoppedShannon_proof W)

end VLF
