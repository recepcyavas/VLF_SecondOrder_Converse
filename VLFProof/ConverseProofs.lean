module

public import VLFProof.Converse
public import VLFProof.CodeProofs

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Assemble (112) from the stopped drift estimates and integrability of the potential. -/
theorem driftComparison_of_stoppedDrifts (W : X → Y → ℝ)
    (hstop : stoppedDrifts W)
    (hL : mainChannel W → ∀ (M : ℕ) (d : Code X Y M), 3 ≤ M → regular W d →
      integrable W d (fun a => potential (terminal W d a)))
    (hc₁ : 0 < capacity W → finiteCOne W → 0 < cOne W)
    (hdef : dmc W → ∀ (M : ℕ) (d : Code X Y M), regular W d → 0 ≤ deficit W d) :
    driftComparison W := by
  intro hw M d hM hd
  refine ⟨hL hw M d hM hd, ?_⟩
  intro r hr hc
  obtain ⟨_,_,_,h⟩ := hstop hw M d hM hd
  obtain ⟨_,hlo,hLbound,hconf₁,hconf₂,_⟩ := h r hr hc
  have hc₁' := hc₁ hw.2.1 hw.2.2
  have hsub : 0 < capacity W - cost X r := sub_pos.mpr hc
  have hhi : highGap W d r ≤ cOne W * (deficit W d / (capacity W - cost X r)) := by
    have := (div_le_iff₀ hc₁').mp (hconf₁.trans hconf₂)
    simpa [mul_comm] using this
  by_cases hpos : 0 ≤ terminalL W d - initialL M - penalty W r
  · rw [max_eq_left hpos]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₁']
    have hb : terminalL W d - initialL M - penalty W r ≤
        cOne W * (deficit W d / (capacity W - cost X r)) := by linarith
    calc
      (capacity W - cost X r) * (terminalL W d - initialL M - penalty W r)
          ≤ (capacity W - cost X r) * (cOne W * (deficit W d / (capacity W - cost X r))) :=
            mul_le_mul_of_nonneg_left hb hsub.le
      _ = deficit W d * cOne W := by field_simp
  · rw [max_eq_right (le_of_not_ge hpos), mul_zero]
    exact hdef hw.1 M d hd

theorem uniformConverse_of_uniformDeficit (W : X → Y → ℝ)
    (hmax : operationalMaximum W) (hdef : uniformDeficit W)
    (hid : deficitIdentity W) (hscale : competitiveScale W) : uniformConverse W := by
  intro hw bar hbar η hη d hd
  have hδ : 0 < (1-bar)*d := mul_pos (sub_pos.mpr hbar.2) hd
  obtain ⟨c,D,_,_,hs⟩ := hscale hw bar hbar η hη
  filter_upwards [hs,hdef hw bar hbar η hη ((1-bar)*d) hδ,
    Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn' hn₀
  intro e he
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he₁ : e < 1 := he.2.1.trans_lt hbar.2
  let M := mStar W n e
  obtain ⟨code,hcode⟩ := (hmax hw.1 n e hN ⟨he.1.le,he₁⟩).1
  have ha : 0 ≤ scale n e := by
    apply le_max_of_le_left
    exact log_nonneg (by exact_mod_cast hn₀)
  by_cases hc : upper W n e ≤ log M
  · obtain ⟨hM,hM',_,_,_⟩ := hn e he M code hcode hc
    have h₁ := hn' e he M code hcode hc
    have h₂ := (hid hw.1 M code n e hcode hM hM').2.2.2
    have h₃ := h₁.trans h₂
    have h₄ : (1-bar)*d*scale n e ≤ (1-e)*d*scale n e :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_left he.2.1 _) hd.le) ha
    change log M ≤ upper W n e + d * scale n e
    unfold upper
    have hden : 0 < 1-e := sub_pos.mpr he₁
    have h₅ : (log M + capacity W / cOne W * scale n e - d * scale n e) *
        (1-e) ≤ (n : ℝ) * capacity W + binEntropy e := by
      unfold fanoDeficit at h₃
      nlinarith only [h₃,h₄]
    have h₆ := (le_div_iff₀ hden).mpr h₅
    linarith
  · exact (le_of_not_ge hc).trans (le_add_of_nonneg_right (mul_nonneg hd.le ha))

theorem operationalMaximum_of_stoppedShannon (W : X → Y → ℝ)
    (hShannon : stoppedShannon W) : operationalMaximum W := by
  intro hw N e hN he
  let B := exp ((capacity W * N + log 2) / (1-e))
  have hne : (sizes W N e).Nonempty := by
    obtain ⟨x⟩ := hw.1
    exact ⟨1,oneMessage_admissible W x hN ⟨he.1,he.2.le⟩⟩
  have hfin : (sizes W N e).Finite := by
    apply (Set.finite_Iic (a := Nat.floor B)).subset
    intro M hM
    obtain ⟨d,hvalid⟩ := hM
    obtain ⟨_,_,hd,hlen,herr⟩ := hvalid
    have hm : (0 : ℝ) < M := by exact_mod_cast hd.1
    have hlo : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hd.1)
    have hc : 0 ≤ capacity W := by
      letI := hw.1
      exact capacity_nonneg hw.2.2
    have hf := (hShannon hw M d hd).2.2.2
    have hf' : (1-e) * log (M : ℝ) ≤ capacity W * N + log 2 :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left herr _) hlo).trans
        (hf.trans (add_le_add (mul_le_mul_of_nonneg_left hlen hc) binEntropy_le_log_two))
    have hLog : log (M : ℝ) ≤ (capacity W * N + log 2) / (1-e) :=
      (le_div_iff₀ (sub_pos.mpr he.2)).mpr (by linarith only [hf'])
    have hB : (M : ℝ) ≤ B := by
      unfold B
      rw [← exp_log hm]
      exact exp_le_exp.mpr hLog
    exact (Nat.le_floor_iff' (Nat.ne_of_gt hd.1)).mpr hB
  exact hne.isGreatest_csSup hfin

end VLF
