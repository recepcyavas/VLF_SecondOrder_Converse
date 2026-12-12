module

public import VLFProof.RegimeExpansionProofs
public import VLFProof.ConcentrationProofs

public noncomputable section
open InfoTheory Real Filter
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem firstOrder_logM_tendsto {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) : Tendsto (fun j => log (s.M j : ℝ)) atTop atTop := by
  have hrate := h.2.2.2.2.2
  have hN := h.2.2.2.2.1
  refine (hrate.pos_mul_atTop (div_pos h.2.1 (sub_pos.mpr h.2.2.1.2)) hN).congr' ?_
  exact Eventually.of_forall fun j => div_mul_cancel₀ _ (h.2.2.2.1 j).1.ne'

theorem firstOrder_M_tendsto {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) : Tendsto s.M atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  have hh := (firstOrder_logM_tendsto h).eventually_gt_atTop (log (m:ℝ))
  filter_upwards [hh] with j hj
  by_cases hm : m = 0
  · omega
  · by_contra! hj'
    have hj1 : 0 < (s.M j:ℝ) := by exact_mod_cast (h.2.2.2.1 j).2.2.1.1
    have hl := log_le_log hj1 (show (s.M j:ℝ) ≤ m by exact_mod_cast hj'.le)
    exact (not_le_of_gt hj) hl

theorem firstOrder_mean_ratio {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) : Tendsto (fun j => mean W (s.code j)/s.N j) atTop (𝓝 1) := by
  obtain ⟨hw,hc,he,hd,hN,hRate⟩ := h
  have hden := sub_pos.mpr he.2
  have hInv := tendsto_inv_atTop_zero.comp hN
  change Tendsto (fun j => (s.N j)⁻¹) atTop (𝓝 0) at hInv
  have hErr : Tendsto (fun j => log 2/s.N j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (log 2)
  have hLow : Tendsto (fun j => ((1-e)*(log (s.M j)/s.N j)-log 2/s.N j)/capacity W)
      atTop (𝓝 1) := by
    have hh := ((hRate.const_mul (1-e)).sub hErr).div_const (capacity W)
    simp only [sub_zero] at hh
    rw [mul_comm (1-e), div_mul_cancel₀ _ hden.ne',div_self hc.ne'] at hh
    exact hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds
  · refine Eventually.of_forall fun j => ?_
    have hr := (hd j).2.2.1
    have hNp := (hd j).1
    have hf := (stoppedShannon_proof W hw (s.M j) (s.code j) hr).2.2.2
    have hx := mul_le_mul_of_nonneg_right (sub_le_sub_left (hd j).2.2.2.2 (1:ℝ))
      (log_nonneg (show (1:ℝ) ≤ s.M j by exact_mod_cast (show 1 ≤ s.M j from hr.1)))
    have hh : (1-e)*log (s.M j)-log 2 ≤ capacity W * mean W (s.code j) := by
      linarith only [hf,hx,binEntropy_le_log_two (p := error W (s.code j))]
    have hh' := div_le_div_of_nonneg_right hh hNp.le
    rw [sub_div,mul_div_assoc,mul_div_assoc] at hh'
    exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm (capacity W)] using hh')
  · exact Eventually.of_forall fun j => (div_le_one₀ (hd j).1).mpr (hd j).2.2.2.1

theorem firstOrder_MAP_error_tendsto {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) :
    Tendsto (fun j => prob W (s.code j) (wrong W (s.code j))) atTop (𝓝 e) := by
  obtain ⟨hw,hc,he,hd,hN,hRate⟩ := h
  let C := capacity W/(1-e)
  have hC : 0 < C := div_pos hc (sub_pos.mpr he.2)
  have hInv := tendsto_inv_atTop_zero.comp hN
  change Tendsto (fun j => (s.N j)⁻¹) atTop (𝓝 0) at hInv
  have hErr : Tendsto (fun j => log 2/s.N j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (log 2)
  have hlower : Tendsto (fun j => 1-(capacity W + log 2/s.N j)/(log (s.M j)/s.N j))
      atTop (𝓝 e) := by
    have hq := ((tendsto_const_nhds (x := capacity W)).add hErr).div hRate hC.ne'
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hq
    have heq : 1-capacity W/(capacity W/(1-e)) = e := by
      rw [div_div_eq_mul_div,mul_comm (capacity W),mul_div_cancel_right₀ _ hc.ne']
      ring
    simp only [add_zero,heq,Pi.div_apply,Pi.sub_apply] at hh
    exact hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · filter_upwards [hRate.eventually (lt_mem_nhds hC)] with j hj
    let d := s.code j
    let D := mapCode W d
    have hreg := (hd j).2.2.1
    obtain ⟨_,hD,hmean,herr,_,_,_⟩ := mapOptimality_proof W hw (s.M j) d hreg
    have hf := (stoppedShannon_proof W hw (s.M j) D hD).2.2.2
    have hNp := (hd j).1
    have hh : (1-error W D)*log (s.M j) ≤ capacity W*s.N j + log 2 := by
      calc
        _ ≤ _ := hf
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hmean.symm ▸ (hd j).2.2.2.1) hc.le) binEntropy_le_log_two
    have hq := div_le_div_of_nonneg_right hh hNp.le
    rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ hNp.ne'] at hq
    have hq' := (le_div_iff₀ hj).mpr hq
    rw [← herr]
    linarith only [hq']
  · exact Eventually.of_forall fun j => by
      obtain ⟨_,_,_,_,hp,herr,_⟩ := mapOptimality_proof W hw (s.M j) (s.code j) (hd j).2.2.1
      exact hp.trans_le (herr.trans (hd j).2.2.2.2)

end VLF

