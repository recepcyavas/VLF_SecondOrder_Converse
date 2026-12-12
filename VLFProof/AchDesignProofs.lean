module

public import VLFProof.AchievabilityProofs
public import VLFProof.CapacityProofs
public import VLFProof.CompetitiveProofs

public noncomputable section
open InfoTheory Real Filter
open scoped Topology
namespace VLF.Ach

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem max_kl_attained {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} (hf : finiteCOne W) :
    ∃ a r, relEntropyReal (W a) (W r) = cOne W := by
  obtain ⟨⟨a,r⟩,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (X × X))
    (fun y => relEntropyReal (W y.1) (W y.2)) Finset.univ_nonempty
  refine ⟨a,r,le_antisymm (rowKL_le_cOne hf a r) ?_⟩
  have h : maxKL W ≤ (relEntropyReal (W a) (W r) : EReal) := by
    unfold maxKL
    refine iSup_le fun a' => iSup_le fun r' => ?_
    rw [relEntropy_of_absCont ((finiteCOne_iff_sameSupport W).mp hf a' r')]
    exact EReal.coe_le_coe_iff.mpr (hmax (a',r') (Finset.mem_univ _))
  have hn : maxKL W ≠ ⊥ := by
    have hh : (relEntropyReal (W a) (W r) : EReal) ≤ maxKL W := by
      rw [← relEntropy_of_absCont ((finiteCOne_iff_sameSupport W).mp hf a r)]
      exact le_iSup_of_le a (le_iSup (fun j => relEntropy (W a) (W j)) r)
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hh
  simpa only [cOne,EReal.toReal_coe] using EReal.toReal_le_toReal h hn (EReal.coe_ne_top _)

theorem designFacts_proof (W : X → Y → ℝ) : designFacts W := by
  intro hw hc hf
  have hdmc : dmc W := ⟨inferInstance,inferInstance,hw⟩
  have hgap := capacity_lt_cOne hdmc hc hf
  obtain ⟨p,hp,hcp⟩ := exists_capacity_eq hw
  obtain ⟨a,r,har⟩ := max_kl_attained hf
  refine ⟨hgap,⟨p,a,r,hp,hcp,har⟩,?_⟩
  intro p a r hd
  have hs := (finiteCOne_iff_sameSupport W).mp hf
  have hp1 := hd.1
  have hneq : W r ≠ W a := by
    intro he
    have h := hd.2.2
    rw [he,relEntropyReal_self] at h
    linarith only [h,hgap,hc]
  have hreverse : 0 < relEntropyReal (W r) (W a) :=
    lt_of_le_of_ne (relEntropyReal_nonneg (hw r) (hw a) (hs r a)) (fun hn =>
      hneq ((relEntropyReal_eq_zero_iff (hw r) (hw a) (hs r a)).mp hn.symm))
  refine ⟨hreverse,?_,hd.2.2,rfl⟩
  rw [← hd.2.1,mutualInfoOf_eq_sum_relEntropy hd.1 hw,Fintype.sum_prod_type]
  simp [jointOf,communication,relEntropyReal, Finset.mul_sum,mul_assoc]

omit [Nonempty X] [Nonempty Y] in
private theorem tunedDuration_split {W : X → Y → ℝ} (p : X → ℝ) (a r : X) {M : ℕ}
    (hM : 2 ≤ M) {s : ℝ} (hs : 1 < s) :
    tunedDuration W p a r M s =
      let bc := overshoot (jointOf p W) (communication W p)
      let ba := overshoot (W a) (confirmation W a r)
      let br := overshoot (W r) (confirmation W r a)
      log (mTilde M)/capacity W + s/cOne W +
      (1/capacity W - 1/cOne W)*log s + bc/capacity W + (log 2+ba)/cOne W +
      (1/s+exp (-s))*((accept s+bc)/capacity W) +
      (1/s)*((s+br)/relEntropyReal (W r) (W a)) := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := tuning_proof M s hM hs
  unfold tunedDuration duration
  rw [h₁,h₂]
  unfold gammaOne accept
  ring

theorem durationEstimate_proof (W : X → Y → ℝ) : durationEstimate W := by
  intro hw hc hf p a r hd
  obtain ⟨hgap,_,hFacts⟩ := designFacts_proof W hw hc hf
  have hC1 := hc.trans hgap
  have hRev := (hFacts p a r hd).1
  let bc := overshoot (jointOf p W) (communication W p)
  let ba := overshoot (W a) (confirmation W a r)
  let br := overshoot (W r) (confirmation W r a)
  let d := relEntropyReal (W r) (W a)
  let A := 1/capacity W - 1/cOne W
  have hA : 0 ≤ A := sub_nonneg.mpr (one_div_le_one_div_of_le hc hgap.le)
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  let K := log 2/cOne W + A*log (1+log 2) + |bc|/capacity W +
    (log 2+|ba|)/cOne W + 2*(1+log 2+|bc|)/capacity W + (1+|br|)/d + 1
  have hdpos : 0 < d := hRev
  refine ⟨K,?_,?_⟩
  · unfold K
    have : 0 ≤ log (1+log 2) := log_nonneg (by linarith only [hlog2])
    positivity
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (1:ℝ)] with n hn
  intro e he he' M hM
  let t := scale n e
  let s := shifted n e
  have ht : 1 ≤ t := hn.trans (le_max_left _ _)
  have htp : 0 < t := zero_lt_one.trans_le ht
  have hsd : s = t + log 2 := rfl
  have hs : 1 < s := by linarith only [ht,hsd,hlog2]
  have hsp := zero_lt_one.trans hs
  have hsbin : log s ≤ log t + log (1+log 2) := by
    rw [← log_mul htp.ne' (show 0 < 1+log 2 by linarith only [hlog2]).ne']
    exact log_le_log hsp (by nlinarith only [hsd,mul_nonneg (sub_nonneg.mpr ht) hlog2.le])
  have hlogp := log_nonneg hs.le
  have hAlog := mul_le_mul_of_nonneg_left hsbin hA
  have hsr : (1/s + exp (-s))*s ≤ 2 := by
    rw [add_mul,div_mul_cancel₀ _ hsp.ne']
    have h := add_one_le_exp s
    have h' : s ≤ exp s := by linarith only [h]
    rw [exp_neg,inv_mul_eq_div]
    linarith only [(div_le_one₀ (exp_pos s)).mpr h']
  have hpos : 0 ≤ 1/s+exp (-s) := by positivity
  have hac : accept s + bc ≤ (1+log 2+|bc|)*s := by
    unfold accept
    have h := mul_le_mul_of_nonneg_left hs.le (add_nonneg hlog2.le (abs_nonneg bc))
    nlinarith only [h,le_abs_self bc,hlogp]
  have hsecond :
      (1/s+exp (-s))*((accept s+bc)/capacity W) ≤ 2*(1+log 2+|bc|)/capacity W := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hc.le
    have hh := mul_le_mul_of_nonneg_left hac hpos
    have hh' := mul_le_mul_of_nonneg_left hsr
      (show 0 ≤ 1+log 2+|bc| by linarith [abs_nonneg bc])
    nlinarith only [hh,hh']
  have hfourth : (1/s)*((s+br)/d) ≤ (1+|br|)/d := by
    have hh : s+br ≤ (1+|br|)*s := by
      nlinarith only [le_abs_self br,mul_le_mul_of_nonneg_left hs.le (abs_nonneg br)]
    have hl := (div_le_iff₀ hsp).mpr hh
    have h := div_le_div_of_nonneg_right hl hdpos.le
    convert h using 1; ring
  have hb := div_le_div_of_nonneg_right (le_abs_self bc) hc.le
  have ha := div_le_div_of_nonneg_right (add_le_add_right (le_abs_self ba) (log 2)) hC1.le
  have hsC : s/cOne W = t/cOne W+log 2/cOne W := by rw [hsd,add_div]
  rw [tunedDuration_split p a r hM hs]
  change log (mTilde M)/capacity W + s/cOne W + A*log s + bc/capacity W +
    (log 2+ba)/cOne W + (1/s+exp (-s))*((accept s+bc)/capacity W) +
    (1/s)*((s+br)/d) ≤ log (mTilde M)/capacity W + t/cOne W + A*log t + K
  unfold K
  linarith only [hAlog,hsecond,hfourth,hb,ha,hsC]

end VLF.Ach
