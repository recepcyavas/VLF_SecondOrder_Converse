module

public import VLFProof.UniformConverseProofs
public import VLFProof.AchWitnessProofs
public import VLFProof.SeedReductionProofs

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem uniformExpansion_of_bounds (W : X → Y → ℝ) (hA : uniformAchievability W)
    (hC : uniformConverse W) : uniformExpansion W := by
  intro hw bar hbar η hη δ hδ
  obtain ⟨K,hK,hAch⟩ := hA hw bar hbar
  have hc := hw.2.1
  have hc1 := hc.trans (capacity_lt_cOne hw.1 hc hw.2.2)
  have hb := sub_pos.mpr hbar.2
  let B := log 2/(1-bar)
  have hB : 0 ≤ B := div_nonneg (log_nonneg (by norm_num)) hb.le
  let t := δ/2
  have ht : 0 < t := div_pos hδ (by norm_num)
  filter_upwards [hAch η hη, hC hw bar hbar η hη t ht,
    eventually_at_scale (isLittleO_log_id_atTop.bound ht),
    eventually_at_scale (eventually_ge_atTop (max 1 (max (K/t) (B/t))))] with n ha hc' hlog hge
  intro e he
  let a := scale n e
  have h₁ : 1 ≤ a := (le_max_left _ _).trans (hge e)
  have hK' : K ≤ t*a := by
    have hh := (le_div_iff₀ ht).mp (le_refl (K/t))
    have hm := mul_le_mul_of_nonneg_right
      ((le_max_left (K/t) (B/t)).trans ((le_max_right _ _).trans (hge e))) ht.le
    have heq : K/t*t = K := div_mul_cancel₀ _ ht.ne'
    linarith only [hm,heq]
  have hB' : B ≤ t*a := by
    have hm := mul_le_mul_of_nonneg_right
      ((le_max_right (K/t) (B/t)).trans ((le_max_right _ _).trans (hge e))) ht.le
    have heq : B/t*t = B := div_mul_cancel₀ _ ht.ne'
    linarith only [hm,heq]
  have he' : e < 1 := he.2.1.trans_lt hbar.2
  have hden := sub_pos.mpr he'
  have hlog' : log a ≤ t*a := by
    have hh := hlog e
    change ‖log a‖ ≤ t*‖a‖ at hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)] at hh
    exact (le_abs_self _).trans hh
  have hlogA : 0 ≤ log a := log_nonneg h₁
  have hcoef : 1-capacity W/cOne W ≤ 1 := sub_le_self _ (div_pos hw.2.1 hc1).le
  have hL := ha e he
  have hU := hc' e he
  have hu : upper W n e = center W n e + binEntropy e/(1-e) := by
    unfold upper center
    rw [add_div]
    ring
  rw [hu] at hU
  have hbin : binEntropy e/(1-e) ≤ B :=
    (div_le_div_of_nonneg_right binEntropy_le_log_two hden.le).trans
      (div_le_div_of_nonneg_left (log_nonneg (by norm_num)) hb (sub_le_sub_left he.2.1 1))
  apply abs_le.mpr
  constructor
  · unfold lower at hL
    have hl := (mul_le_of_le_one_left hlogA hcoef).trans hlog'
    change -(δ*a) ≤ logM W n e-center W n e
    change center W n e-(1-capacity W/cOne W)*log a-K ≤ logM W n e at hL
    unfold t at hl hK'
    nlinarith only [hl,hL,hK']
  · change (logM W n e-center W n e) ≤ δ*a
    change logM W n e ≤ center W n e + binEntropy e/(1-e) + t*a at hU
    unfold t at hB' hU
    nlinarith only [hB',hbin,hU]

theorem fundamentalExpansion_proof (W : X → Y → ℝ)
    (hEJS : ejsInput Y) (hsib : sibsonInput W) (hYT : Ach.yavasTanInput W) :
    fundamentalExpansion W := by
  have hA : uniformAchievability W := by
    intro hw
    letI := hw.1.1
    letI := hw.1.2.1
    exact Ach.uniformAchievability_of_witness W (operationalMaximum_proof W)
      (Ach.uniformWitness_proof W hYT (Ach.reduceSeeds_proof W)) hw
  have hC := uniformConverse_proof W hEJS hsib
  exact ⟨hA,hC,uniformExpansion_of_bounds W hA hC⟩

theorem sequenceExpansion_of_uniform (W : X → Y → ℝ) (hU : uniformExpansion W) :
    sequenceExpansion W := by
  intro hw bar hbar η hη e _ he
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hU hw bar hbar η hη c hc,he,log_nat_tendsto_atTop.eventually_ge_atTop 1] with n hn he' hlog
  have ha : 0 ≤ scale n (e n) := zero_le_one.trans (hlog.trans (le_max_left _ _))
  simpa only [Real.norm_eq_abs,abs_of_nonneg ha] using hn (e n) he'

end VLF
