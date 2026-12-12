module

public import VLFProof.FirstOrderBasicProofs
public import VLFProof.TerminalEventsProofs

public noncomputable section
open InfoTheory Real Filter
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem firstOrder_eventually_size {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) :
    ∀ᶠ j in atTop, 3 ≤ s.M j ∧ e < 1-1/(s.M j:ℝ) := by
  have hd := sub_pos.mpr h.2.2.1.2
  have hM := firstOrder_M_tendsto h
  have ht := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hM))
  filter_upwards [hM.eventually_ge_atTop 3,ht.eventually (gt_mem_nhds hd)] with j hj hj'
  refine ⟨hj,?_⟩
  change (s.M j : ℝ)⁻¹ < 1-e at hj'
  rw [one_div]
  linarith only [hj']

theorem width_ge_log_sub_two {M : ℕ} (hM : 2 ≤ M) :
    log (M:ℝ)-log 2 ≤ width M := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  unfold width
  rw [← log_div (show (M:ℝ) ≠ 0 by linarith only [hm]) (by norm_num)]
  exact log_le_log (by positivity) (by linarith only [hm])

theorem width_le_log {M : ℕ} (hM : 2 ≤ M) : width M ≤ log (M:ℝ) := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  unfold width
  exact log_le_log (by linarith only [hm]) (sub_le_self _ zero_le_one)

theorem firstOrder_width_ratio {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) :
    Tendsto (fun j => width (s.M j)/s.N j) atTop (𝓝 (capacity W/(1-e))) := by
  have hRate := h.2.2.2.2.2
  have hN := h.2.2.2.2.1
  have hM := (firstOrder_M_tendsto h).eventually_ge_atTop 2
  have hErr : Tendsto (fun j => log 2/s.N j) atTop (𝓝 0) := by
    have hInv := tendsto_inv_atTop_zero.comp hN
    change Tendsto (fun j => (s.N j)⁻¹) atTop (𝓝 0) at hInv
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (log 2)
  have hlo := hRate.sub hErr
  simp only [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hRate
  · filter_upwards [hM] with j hj
    change log (s.M j)/s.N j-log 2/s.N j ≤ width (s.M j)/s.N j
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (width_ge_log_sub_two hj) (h.2.2.2.1 j).1.le
  · filter_upwards [hM] with j hj
    exact div_le_div_of_nonneg_right (width_le_log hj) (h.2.2.2.1 j).1.le

theorem firstOrder_deficit_ratio {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) :
    Tendsto (fun j => fanoDeficit W (s.N j) (s.M j) e/s.N j) atTop (𝓝 0) := by
  obtain ⟨hw,hc,he,hd,hN,hRate⟩ := h
  have hInv := tendsto_inv_atTop_zero.comp hN
  change Tendsto (fun j => (s.N j)⁻¹) atTop (𝓝 0) at hInv
  have hErr : Tendsto (fun j => binEntropy e/s.N j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (binEntropy e)
  have hh := ((tendsto_const_nhds (x := capacity W)).add hErr).sub (hRate.const_mul (1-e))
  simp only [add_zero] at hh
  rw [mul_comm (1-e),div_mul_cancel₀ _ (sub_pos.mpr he.2).ne',sub_self] at hh
  apply hh.congr
  intro j
  unfold fanoDeficit
  rw [sub_div,add_div,mul_div_cancel_right₀ _ (hd j).1.ne',mul_div_assoc]

theorem firstOrder_polar_tendsto {W : X → Y → ℝ} (hsib : sibsonInput W)
    {e : ℝ} {s : Family X Y} (h : firstOrder W e s) :
    Tendsto (fun j => polarMoment W (s.code j)) atTop (𝓝 0) := by
  obtain ⟨hw,hc,he,hd,hN,hRate⟩ := h
  have hFO : firstOrder W e s := ⟨hw,hc,he,hd,hN,hRate⟩
  letI := hw.1
  obtain ⟨p,hp,hcap⟩ := exists_capacity_eq hw.2.2
  let C := capacity W/(1-e)
  have hC : 0 < C := div_pos hc (sub_pos.mpr he.2)
  have hC2 : 0 < C/2 := half_pos hC
  let B := bCh W p ^ 2/(4*(C/2))+cZero
  have hwidth := firstOrder_width_ratio hFO
  have hDef := firstOrder_deficit_ratio hFO
  have hInv := tendsto_inv_atTop_zero.comp hN
  change Tendsto (fun j => (s.N j)⁻¹) atTop (𝓝 0) at hInv
  have hB : Tendsto (fun j => B/s.N j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul B
  have hUpper : Tendsto (fun j => (B/s.N j + fanoDeficit W (s.N j) (s.M j) e/s.N j)/
      (kappa*(width (s.M j)/s.N j))) atTop (𝓝 0) := by
    have hh := (hB.add hDef).div (hwidth.const_mul kappa) (mul_ne_zero kappa_pos.ne' hC.ne')
    simp only [add_zero,zero_div] at hh
    exact hh.congr fun _ => rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · refine Eventually.of_forall fun j => terminal_avg_nonneg hw.2.2 (hd j).2.2.1 fun a => ?_
    have hz := risk_mem_Icc hw.2.2 (hd j).2.2.1 a
    exact mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  · filter_upwards [hwidth.eventually (lt_mem_nhds (show C/2 < C by linarith only [hC])),
      firstOrder_eventually_size hFO] with j hW hSize
    obtain ⟨hM,hsmall⟩ := hSize
    have hNp := (hd j).1
    have hW' := (lt_div_iff₀ hNp).mp hW
    have hWd : 0 < width (s.M j) := (mul_pos hC2 hNp).trans hW'
    have hv := (terminalConcentration_proof W hsib) hw hc p ⟨hp,hcap⟩
      (s.M j) (s.code j) (s.N j) e (hd j) hM hsmall
    have hh : bCh W p ^ 2*s.N j/(4*width (s.M j)) ≤ bCh W p ^ 2/(4*(C/2)) := by
      calc
        _ ≤ bCh W p ^ 2*s.N j/(4*((C/2)*s.N j)) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hNp.le)
            (by positivity) (mul_le_mul_of_nonneg_left hW'.le (by norm_num))
        _ = _ := by field_simp [hNp.ne',hC.ne']
    refine hv.trans ?_
    have hl : bCh W p ^ 2*s.N j/(4*width (s.M j))+fanoDeficit W (s.N j) (s.M j) e+cZero ≤
        B+fanoDeficit W (s.N j) (s.M j) e := by unfold B; linarith only [hh]
    refine (div_le_div_of_nonneg_right hl (mul_pos kappa_pos hWd).le).trans_eq ?_
    field_simp [hNp.ne',hWd.ne',kappa_pos.ne']
    <;> ring

end VLF
