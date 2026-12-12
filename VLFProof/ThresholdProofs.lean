module

public import VLFProof.Converse
public import VLFProof.CapacityProofs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public noncomputable section
open InfoTheory Real Asymptotics Filter
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem radius_tendsto_zero : Tendsto radius atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => a*log a) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop
  unfold radius
  simp only [neg_div]
  exact (tendsto_rpow_neg_atTop (show 0 < (1:ℝ)/3 by norm_num)).comp h

theorem radius_eventually_pos : ∀ᶠ a : ℝ in atTop, 0 < radius a := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
  exact rpow_pos_of_pos (mul_pos (zero_lt_one.trans ha) (log_pos ha)) _

theorem cost_radius_tendsto_zero (X : Type) [Fintype X] :
    Tendsto (fun a => cost X (radius a)) atTop (𝓝 0) := by
  have hc : Continuous (cost X) := binEntropy_continuous.add (continuous_id.mul continuous_const)
  have h := hc.continuousAt (x := (0:ℝ)) |>.tendsto.comp radius_tendsto_zero
  change Tendsto (fun a => cost X (radius a)) atTop (𝓝 (cost X 0)) at h
  simpa [cost] using h

theorem inverse_sq_radius_ratio {a : ℝ} (ha : 1 < a) :
    (radius a ^ 2)⁻¹ / a = (log a / a^((1:ℝ)/2))^((2:ℝ)/3) := by
  have h0 : 0 < a := zero_lt_one.trans ha
  have hlog := log_pos ha
  have hbase : 0 < a * log a := mul_pos h0 hlog
  change (radius a ^ 2)⁻¹ / a = _
  have hr : (radius a ^ 2)⁻¹ = (a*log a)^((2:ℝ)/3) := by
    unfold radius
    rw [← rpow_mul_natCast hbase.le, ← rpow_neg hbase.le]
    norm_num
  rw [hr,mul_rpow h0.le hlog.le,div_rpow hlog.le (rpow_nonneg h0.le _),← rpow_mul h0.le]
  have hcomb : a^((2:ℝ)/3) * a^((1:ℝ)/2*(2/3)) = a := by
    rw [← rpow_add h0,show (2:ℝ)/3+1/2*(2/3) = 1 by norm_num,rpow_one]
  exact (div_eq_div_iff h0.ne' (rpow_pos_of_pos h0 _).ne').mpr (by
    linear_combination log a ^ ((2:ℝ)/3) * hcomb)

theorem inverse_sq_radius_ratio_tendsto :
    Tendsto (fun a => (radius a ^ 2)⁻¹ / a) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show 0 < (1:ℝ)/2 by norm_num)).tendsto_div_nhds_zero
  have hc : Continuous (fun t : ℝ => t^((2:ℝ)/3)) := continuous_rpow_const (by norm_num)
  have h' := hc.continuousAt.tendsto.comp h
  simp only [zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0)] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with a ha
  exact (inverse_sq_radius_ratio ha).symm

theorem inverse_radius_ratio_tendsto :
    Tendsto (fun a => (radius a)⁻¹ / a) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inverse_sq_radius_ratio_tendsto
  · filter_upwards [radius_eventually_pos, eventually_gt_atTop (0 : ℝ)] with a ha ha'
    exact div_nonneg (inv_nonneg.mpr ha.le) ha'.le
  · filter_upwards [radius_eventually_pos, radius_tendsto_zero.eventually (gt_mem_nhds zero_lt_one),
      eventually_gt_atTop (0 : ℝ)] with a ha ha₁ ha'
    have hb : 1 ≤ (radius a)⁻¹ := (one_le_inv₀ ha).mpr ha₁.le
    rw [← inv_pow]
    apply div_le_div_of_nonneg_right _ ha'.le
    nlinarith only [mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr hb)]

theorem thresholdLimits_proof (W : X → Y → ℝ) : thresholdLimits W := by
  intro hw
  have hcost := cost_radius_tendsto_zero X
  refine ⟨?_,hcost,?_⟩
  · filter_upwards [radius_eventually_pos, radius_tendsto_zero.eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      hcost.eventually (gt_mem_nhds hw.2.1)] with a ha hb hc
    exact ⟨⟨ha,hb⟩,hc⟩
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · have h := inverse_radius_ratio_tendsto.add
        (inverse_sq_radius_ratio_tendsto.const_mul (1/(2*lambdaMin W^3)))
      simp only [mul_zero,add_zero] at h
      refine h.congr' ?_
      filter_upwards [] with a
      unfold penalty
      ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha hz
      exact (ha.ne' hz).elim

end VLF
