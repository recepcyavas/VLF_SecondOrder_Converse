module

public import VLFProof.TerminalLimitsProofs
public import VLFProof.AggregateTailProofs

public noncomputable section
open InfoTheory Real Filter
open scoped Classical Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
variable {W : X → Y → ℝ} {d : Code X Y M}

theorem timeOn_integrable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hW : IsChannel W) (hd : regular W d) (B : Atom Y M 3 → Prop) :
    integrable W d (fun a => (τ a:ℝ) * flag (B a)) := by
  apply integrable_of_time_bound hW hd (K := 1)
  intro a
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _))]
  exact mul_le_mul_of_nonneg_left (flag_le_one _) (Nat.cast_nonneg _)

theorem timeOn_nonneg {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hW : IsChannel W) (hd : regular W d) (B : Atom Y M 3 → Prop) :
    0 ≤ timeOn W d B :=
  terminal_avg_nonneg hW hd fun _ => mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _)

theorem timeOn_add_compl (hW : IsChannel W) (hd : regular W d) (B : Atom Y M 3 → Prop) :
    timeOn W d B + timeOn W d (fun a => ¬ B a) = mean W d := by
  unfold timeOn onEvent mean
  rw [← terminal_avg_add (timeOn_integrable hW hd B) (timeOn_integrable hW hd (fun a => ¬ B a))]
  exact tsum_congr fun a => congrArg (mass W d a * ·) (by by_cases h : B a <;> simp [flag,h])

theorem timeOn_ambiguous_le_double_wrong (hW : dmc W) (hd : regular W d) :
    timeOn W d (ambiguous W d) ≤ 2*timeOn W d (wrong W d) := by
  have hEq : timeOn W d (wrong W d) = avg W d (fun a => (τ a:ℝ)*risk W d a) :=
    (mapOptimality_proof W hW _ d hd).2.2.2.2.2.2 _ (fun a b h => by rw [tau_eq_of_padded_eq h]) hd.2.2.2
  have hi : integrable W d (fun a => (τ a:ℝ)*risk W d a) := by
    apply integrable_of_time_bound hW.2.2 hd (K := 1)
    intro a
    have hr := risk_mem_Icc hW.2.2 hd a
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.1)]
    exact mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg _)
  rw [hEq,← terminal_avg_mul_left]
  exact terminal_avg_mono hW.2.2 hd (timeOn_integrable hW.2.2 hd _) (terminal_integrable_mul_left 2 hi)
    (fun a => by
      have hr := risk_mem_Icc hW.2.2 hd a
      by_cases h : ambiguous W d a
      · have hh : 1 ≤ 2*risk W d a := by
          change 1/2 < risk W d a at h
          linarith only [h]
        rw [flag,ite_eq_left h,mul_one]
        nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (τ a) : (0:ℝ) ≤ τ a)]
      · rw [flag,ite_eq_right h,mul_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr.1))

theorem tailGiven_nonneg {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} {d : Code X Y M} (hW : IsChannel W) (hd : regular W d) (B : Atom Y M 3 → Prop)
    (x : ℝ) : 0 ≤ tailGiven W d B x :=
  div_nonneg (terminal_avg_nonneg hW hd (fun _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)))
    (terminal_prob_Icc hW hd B).1

theorem tailGiven_le_normalized_time (hW : IsChannel W) (hd : regular W d)
    (B : Atom Y M 3 → Prop) {N ν : ℝ} (hN : 0 < N) (hν : 0 < ν)
    (hp : 0 < prob W d B) :
    tailGiven W d B (ν*N) ≤ (timeOn W d B/N)/(ν*prob W d B) := by
  have hf : integrable W d (fun a => flag (ν*N < (τ a:ℝ)) * flag (B a)) := by
    apply integrable_of_bounded hW hd (K := 1)
    intro a
    by_cases h : ν*N < (τ a:ℝ) <;> by_cases hb : B a <;> simp [flag,h,hb]
  have h : ν*N * onEvent W d B (fun a => flag (ν*N < (τ a:ℝ))) ≤ timeOn W d B := by
    unfold onEvent timeOn
    rw [← terminal_avg_mul_left]
    refine terminal_avg_mono hW hd (terminal_integrable_mul_left _ hf)
      (timeOn_integrable hW hd B) fun a => ?_
    change ν*N * (flag (ν*N < (τ a:ℝ)) * flag (B a)) ≤ (τ a:ℝ) * flag (B a)
    by_cases h : ν*N < (τ a:ℝ)
    · rw [show flag (ν*N < (τ a:ℝ)) = 1 from ite_eq_left h,one_mul]
      exact mul_le_mul_of_nonneg_right h.le (flag_nonneg _)
    · rw [show flag (ν*N < (τ a:ℝ)) = 0 from ite_eq_right h,zero_mul,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _)
  unfold tailGiven conditional
  apply (div_le_div_iff₀ hp (mul_pos hν hp)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hN).mpr
  calc
    _ = (ν*N*onEvent W d B (fun a => flag (ν*N < (τ a:ℝ)))) * prob W d B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h hp.le

theorem firstOrder_correct_time_ratio (W : X → Y → ℝ) {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) :
    Tendsto (fun j => timeOn W (s.code j) (fun a => ¬ wrong W (s.code j) a)/s.N j)
      atTop (𝓝 1) := by
  obtain ⟨hw,hc,he,hd,hN,hRate⟩ := h
  have hFO : firstOrder W e s := ⟨hw,hc,he,hd,hN,hRate⟩
  obtain ⟨K,m₀,hK,hm₀,hGood⟩ := (Early.correctTime_proof W) hw hc
  let eMap := fun j => prob W (s.code j) (wrong W (s.code j))
  have hE : Tendsto eMap atTop (𝓝 e) := firstOrder_MAP_error_tendsto hFO
  have hMain : Tendsto (fun j => (1-eMap j)*(log (s.M j)/s.N j)/capacity W) atTop (𝓝 1) := by
    have hh := (((tendsto_const_nhds (x := (1:ℝ))).sub hE).mul hRate).div_const (capacity W)
    rw [show (1-e)*(capacity W/(1-e))/capacity W = 1 by
      field_simp [(sub_pos.mpr he.2).ne',hc.ne']] at hh
    exact hh
  have hInv := tendsto_inv_atTop_zero.comp hN
  change Tendsto (fun j => (s.N j)⁻¹) atTop (𝓝 0) at hInv
  have hz : Tendsto (fun j => log (s.M j)/(s.N j)^2) atTop (𝓝 0) := by
    have h := hRate.mul hInv
    simp only [mul_zero] at h
    refine h.congr fun j => ?_
    ring
  have hsqrt : Tendsto (fun j => sqrt (log (s.M j))/s.N j) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hz
    simp only [sqrt_zero] at hh
    refine hh.congr fun j => ?_
    change sqrt (log (s.M j)/(s.N j)^2) = _
    rw [Real.sqrt_div (log_nonneg (by exact_mod_cast
          (show 1 ≤ s.M j from (hd j).2.2.1.1))), Real.sqrt_sq_eq_abs,
      abs_of_pos (hd j).1]
  have hLow := hMain.sub (hsqrt.const_mul K)
  simp only [mul_zero,sub_zero] at hLow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow (tendsto_const_nhds (x := (1:ℝ)))
  · filter_upwards [(firstOrder_M_tendsto hFO).eventually_ge_atTop m₀] with j hj
    let d := s.code j
    have hr := (hd j).2.2.1
    have hreg := (map_regular_and_mean W d hr).1
    have hh := hGood (s.M j) (mapCode W d) hj hreg
    have heq : error W (mapCode W d) = eMap j := rfl
    have hcomp : timeOn W (mapCode W d) (fun a => estimate (mapCode W d) a = msg a) =
        timeOn W d (fun a => ¬ wrong W d a) := by
      unfold timeOn onEvent avg
      exact tsum_congr fun a => by simp only [wrong,not_not]; rfl
    rw [heq,hcomp] at hh
    have hh' := div_le_div_of_nonneg_right hh (hd j).1.le
    rw [sub_div,mul_div_assoc K,mul_div_assoc,mul_div_assoc (1-eMap j),div_right_comm (log (s.M j))] at hh'
    rw [← mul_div_assoc (1-eMap j)] at hh'
    exact hh'
  · exact Eventually.of_forall fun j => by
      have hh := timeOn_add_compl hw.2.2 (hd j).2.2.1 (wrong W (s.code j))
      have hn := timeOn_nonneg hw.2.2 (hd j).2.2.1 (wrong W (s.code j))
      apply (div_le_one₀ (hd j).1).mpr
      linarith only [hh,hn,(hd j).2.2.2.1]

theorem timeLimits_proof (W : X → Y → ℝ) {e : ℝ} {s : Family X Y}
    (h : firstOrder W e s) (hTerm : terminalLimits W e s) : timeLimits W s := by
  let d := s.code
  have hd (j : ℕ) : regular W (d j) := (h.2.2.2.1 j).2.2.1
  have hN (j : ℕ) : 0 < s.N j := (h.2.2.2.1 j).1
  have hw := h.1.2.2
  have hmean := firstOrder_mean_ratio h
  have hGood := firstOrder_correct_time_ratio W h
  have hWrong : Tendsto (fun j => timeOn W (d j) (wrong W (d j))/s.N j) atTop (𝓝 0) := by
    have hh := hmean.sub hGood
    simp only [sub_self] at hh
    refine hh.congr fun j => ?_
    rw [← sub_div,← timeOn_add_compl hw (hd j) (wrong W (d j)),add_sub_cancel_right]
  have hA : Tendsto (fun j => timeOn W (d j) (ambiguous W (d j))/s.N j) atTop (𝓝 0) := by
    have hh := hWrong.const_mul 2
    simp only [mul_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun j =>
        div_nonneg (timeOn_nonneg hw (hd j) _) (hN j).le
    · exact Eventually.of_forall fun j => by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (timeOn_ambiguous_le_double_wrong h.1 (hd j)) (hN j).le
  have hAc : Tendsto (fun j => timeOn W (d j) (clearEvent W (d j))/s.N j) atTop (𝓝 1) := by
    have hh := hmean.sub hA
    simp only [sub_zero] at hh
    refine hh.congr fun j => ?_
    rw [← sub_div,← timeOn_add_compl hw (hd j) (ambiguous W (d j)),add_sub_cancel_left]
    rfl
  refine ⟨hmean,hWrong,hA,hAc,?_⟩
  intro ν hν
  have hGeneral (B : ∀ j, Atom Y (s.M j) 3 → Prop)
      (hp : Tendsto (fun j => prob W (d j) (B j)) atTop (𝓝 e))
      (ht : Tendsto (fun j => timeOn W (d j) (B j)/s.N j) atTop (𝓝 0)) :
      Tendsto (fun j => tailGiven W (d j) (B j) (ν*s.N j)) atTop (𝓝 0) := by
    have he := h.2.2.1.1
    have hbound := ht.div (hp.const_mul ν) (mul_pos hν he).ne'
    simp only [zero_div] at hbound
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    · exact Eventually.of_forall fun j => tailGiven_nonneg hw (hd j) _ _
    · filter_upwards [hp.eventually (lt_mem_nhds he)] with j hj
      exact tailGiven_le_normalized_time hw (hd j) (B j) (hN j) hν hj
  exact ⟨hGeneral (fun j => wrong W (d j)) hTerm.1 hWrong,
    hGeneral (fun j => ambiguous W (d j)) hTerm.2.2.1 hA⟩

theorem firstOrderStructure_proof (W : X → Y → ℝ) (hsib : sibsonInput W) :
    firstOrderStructure W := by
  intro e s h
  have ht := terminalLimits_proof W hsib h
  exact ⟨ht,timeLimits_proof W h ht⟩

end VLF
