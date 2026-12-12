module

public import VLFProof.FirstOrderPolarProofs

public noncomputable section
open InfoTheory Real Filter
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem terminalLimits_proof (W : X → Y → ℝ) (hsib : sibsonInput W)
    {e : ℝ} {s : Family X Y} (h : firstOrder W e s) : terminalLimits W e s := by
  let d := s.code
  have hW := h.1.2.2
  have hd (j : ℕ) : regular W (d j) := (h.2.2.2.1 j).2.2.1
  have he := h.2.2.1
  have hP := firstOrder_MAP_error_tendsto h
  have hV := firstOrder_polar_tendsto hsib h
  have hV2 : Tendsto (fun j => 2*polarMoment W (d j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hV.const_mul 2
  let A := fun j => prob W (d j) (ambiguous W (d j))
  let Acompl := fun j => prob W (d j) (clearEvent W (d j))
  let E := fun j => prob W (d j) (wrong W (d j))
  let D := fun j => prob W (d j) (fun a => ¬ (ambiguous W (d j) a ↔ wrong W (d j) a))
  have hD : Tendsto D atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV2
    · exact Eventually.of_forall fun j => (terminal_prob_Icc hW (hd j) _).1
    · exact Eventually.of_forall fun j => ambiguity_error_mismatch_le h.1 (hd j)
  have hdiff : Tendsto (fun j => A j-E j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun j => -D j) atTop (𝓝 0) by simpa only [neg_zero] using hD.neg) hD
    · exact Eventually.of_forall fun j =>
        (abs_le.mp (terminal_prob_difference_le hW (hd j) (ambiguous W (d j)) (wrong W (d j)))).1
    · exact Eventually.of_forall fun j =>
        (abs_le.mp (terminal_prob_difference_le hW (hd j) (ambiguous W (d j)) (wrong W (d j)))).2
  have hA : Tendsto A atTop (𝓝 e) := by
    have ht := hdiff.add hP
    simp only [zero_add] at ht
    exact ht.congr fun j => sub_add_cancel (A j) (E j)
  have hAc : Tendsto Acompl atTop (𝓝 (1-e)) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ))).sub hA
    exact hh.congr fun j => (terminal_prob_compl hW (hd j) (ambiguous W (d j))).symm
  have hp := hP.eventually (lt_mem_nhds he.1)
  have ha := hA.eventually (lt_mem_nhds he.1)
  have hac := hAc.eventually (lt_mem_nhds (sub_pos.mpr he.2))
  refine ⟨hP,hV,hA,hD,?_,?_,?_⟩
  · filter_upwards [hp,ha,hac] with j hj hj' hj''
    exact ⟨hj,hj',hj''⟩
  · have ht : Tendsto (fun j => onEvent W (d j) (clearEvent W (d j)) (risk W (d j))) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV2
      · exact Eventually.of_forall fun j => terminal_avg_nonneg hW (hd j) fun a =>
          mul_nonneg (risk_mem_Icc hW (hd j) a).1 (flag_nonneg _)
      · exact Eventually.of_forall fun j => branch_clear_risk_le hW (hd j)
    have hh := ht.div hAc (sub_pos.mpr he.2).ne'
    rw [zero_div] at hh
    exact hh.congr fun _ => rfl
  · have ht : Tendsto (fun j => onEvent W (d j) (ambiguous W (d j))
        (fun a => 1-risk W (d j) a)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hV2
      · exact Eventually.of_forall fun j => terminal_avg_nonneg hW (hd j) fun a =>
          mul_nonneg (sub_nonneg.mpr (risk_mem_Icc hW (hd j) a).2) (flag_nonneg _)
      · exact Eventually.of_forall fun j => branch_ambiguous_success_le hW (hd j)
    have hh := ht.div hA he.1.ne'
    rw [zero_div] at hh
    exact hh.congr fun _ => rfl

end VLF
