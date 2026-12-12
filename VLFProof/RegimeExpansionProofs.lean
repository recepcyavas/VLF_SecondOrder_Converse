module

public import VLFProof.MainExpansionProofs

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem expansion_along (W : X → Y → ℝ) (hU : uniformExpansion W) (hw : mainChannel W)
    {bar η : ℝ} (hb : bar ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo (0:ℝ) (cOne W))
    {e : ℕ → ℝ} (he : ∀ᶠ n in atTop, inRange W bar η n (e n)) :
    (fun n : ℕ => logM W n (e n) - center W n (e n)) =o[atTop] fun n : ℕ => scale n (e n) := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [hU hw bar hb η hη c hc,he,log_nat_tendsto_atTop.eventually_ge_atTop 1] with n hn he' hlog
  have ha : 0 ≤ scale n (e n) := zero_le_one.trans (hlog.trans (le_max_left _ _))
  simpa only [Real.norm_eq_abs,abs_of_nonneg ha] using hn (e n) he'

theorem fixedError_of_uniform (W : X → Y → ℝ) (hU : uniformExpansion W) : fixedError W := by
  intro hw e he
  have hC1 : 0 < cOne W := hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)
  let η := cOne W/2
  have hη : η ∈ Set.Ioo (0:ℝ) (cOne W) := ⟨div_pos hC1 (by norm_num),by unfold η; linarith⟩
  have hden : 0 < cOne W-η := sub_pos.mpr hη.2
  have hLinear := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (log (1/e)/(cOne W-η))
  have hdom : ∀ᶠ n : ℕ in atTop, inRange W e η n e := by
    filter_upwards [hLinear] with n hn
    exact ⟨he.1,le_rfl,by linarith only [(div_le_iff₀ hden).mp hn]⟩
  have h := expansion_along W hU hw he hη (e := fun _ => e) hdom
  have heq : ∀ᶠ n : ℕ in atTop, scale n e = log n := by
    filter_upwards [log_nat_tendsto_atTop.eventually_ge_atTop (log (1/e))] with n hn
    exact max_eq_left hn
  refine h.congr' ?_ heq
  filter_upwards [heq] with n hn
  unfold center
  rw [hn]

theorem polynomialError_of_uniform (W : X → Y → ℝ) (hU : uniformExpansion W) :
    polynomialError W := by
  intro hw β hβ
  have hC1 : 0 < cOne W := hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)
  let η := cOne W/2
  have hη : η ∈ Set.Ioo (0:ℝ) (cOne W) := ⟨div_pos hC1 (by norm_num),by unfold η; linarith⟩
  let e := fun n : ℕ => (n:ℝ)^(-β)
  have hE : Tendsto e atTop (𝓝 0) := (tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop
  have hden : 0 < (cOne W-η)/β := div_pos (sub_pos.mpr hη.2) hβ
  have hLinear := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (isLittleO_log_id_atTop.bound hden)
  have hlog (n : ℕ) (hn : 0 < n) : log (1/e n) = β*log n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold e
    rw [one_div,log_inv,log_rpow hn']
    ring
  have hdom : ∀ᶠ n : ℕ in atTop, inRange W (1/2) η n (e n) := by
    filter_upwards [hE.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
      eventually_gt_atTop (0:ℕ),hLinear] with n hn hn' hL
    have h0 : (0:ℝ) < n := by exact_mod_cast hn'
    refine ⟨rpow_pos_of_pos h0 _,hn.le,?_⟩
    rw [hlog n hn']
    have hL' : log (n:ℝ) ≤ (cOne W-η)/β*n := by
      change ‖log (n:ℝ)‖ ≤ _ * ‖id (n:ℝ)‖ at hL
      simpa only [Real.norm_eq_abs,id_eq,abs_of_nonneg h0.le] using (le_abs_self _).trans
        (show |log (n:ℝ)| ≤ _ from hL)
    have h := mul_le_mul_of_nonneg_right hL' hβ.le
    rw [mul_right_comm,div_mul_cancel₀ _ hβ.ne'] at h
    simpa only [mul_comm β] using h
  have h := expansion_along W hU hw (by norm_num : (1/2:ℝ) ∈ Set.Ioo 0 1) hη hdom
  have heq : ∀ᶠ n : ℕ in atTop, scale n (e n) = max 1 β * log n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold scale
    rw [hlog n hn,max_mul_of_nonneg _ _ (log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)),one_mul]
  have hh : (fun n : ℕ => logM W n (e n) - (n*capacity W/(1-e n)-
      capacity W/cOne W*max 1 β*log n)) =o[atTop] (fun n : ℕ => max 1 β*log n) := by
    refine h.congr' ?_ heq
    filter_upwards [heq] with n hn
    unfold center
    rw [hn]
    ring
  exact hh.trans_isBigO (isBigO_const_mul_self _ _ _)

theorem stopFeedbackUpper_of_uniform (W : X → Y → ℝ) (hU : uniformConverse W) :
    stopFeedbackUpper W := by
  intro hw e he δ hδ
  have hC1 : 0 < cOne W := hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)
  let η := cOne W/2
  have hη : η ∈ Set.Ioo (0:ℝ) (cOne W) := ⟨div_pos hC1 (by norm_num),by unfold η; linarith⟩
  have hden := sub_pos.mpr he.2
  have hden' := sub_pos.mpr hη.2
  let B := binEntropy e/(1-e)
  let t := δ/2
  have ht : 0 < t := div_pos hδ (by norm_num)
  have hevent := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (log (1/e)/(cOne W-η))
  filter_upwards [hU hw e he η hη t ht,hevent,eventually_gt_atTop (0:ℕ),
    log_nat_tendsto_atTop.eventually_ge_atTop (max (log (1/e)) (B/t))] with n hn hScale hn' hlog
  intro M d hd _
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hin : inRange W e η n e :=
    ⟨he.1,le_rfl,by linarith only [(div_le_iff₀ hden').mp hScale]⟩
  have hM : M ≤ mStar W n e :=
    (operationalMaximum_proof W hw.1 n e hnR ⟨he.1.le,he.2⟩).2 ⟨d,hd⟩
  have hlogM : log (M:ℝ) ≤ logM W n e :=
    log_le_log (by exact_mod_cast hd.2.2.1.1) (by exact_mod_cast hM)
  have hC := hlogM.trans (hn e hin)
  have hScale' : scale n e = log n := max_eq_left ((le_max_left _ _).trans hlog)
  have hB : B ≤ t*log n := by
    have hh := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hlog)
    linarith only [hh]
  unfold upper at hC
  rw [hScale',add_div] at hC
  change log (M:ℝ) ≤ n*capacity W/(1-e) - capacity W/cOne W * log n + δ * log n
  change log (M:ℝ) ≤ n*capacity W/(1-e) + B - capacity W/cOne W*log n + t*log n at hC
  unfold t at hB hC
  nlinarith only [hB,hC]


private theorem errorRate_of_exponential {E : ℝ} {e r : ℕ → ℝ}
    (hE : 0 < E) (hr : r =o[atTop] fun n : ℕ => (n:ℝ))
    (he : ∀ᶠ n in atTop, e n = exp (-E*n+r n)) :
    Tendsto e atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, scale n (e n) = E*(n:ℝ)-r n) ∧
      Tendsto (fun n : ℕ => (E*(n:ℝ)-r n)/n) atTop (𝓝 E) := by
  have hnorm : Tendsto (fun n : ℕ => (E*(n:ℝ)-r n)/n) atTop (𝓝 E) := by
    have h := (tendsto_const_nhds (x := E)).sub hr.tendsto_div_nhds_zero
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [sub_div,mul_div_cancel_right₀ E (by exact_mod_cast hn.ne')]
  have hpos : Tendsto (fun n : ℕ => E*(n:ℝ)-r n) atTop atTop := by
    refine (hnorm.pos_mul_atTop hE (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
  refine ⟨?_,?_,hnorm⟩
  · have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpos)
    exact h.congr' (he.mono fun n hn => by
      change exp (-(E*(n:ℝ)-r n)) = e n
      rw [hn]
      congr 1
      ring)
  · have hlog := (isLittleO_log_id_atTop.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).tendsto_div_nhds_zero
    have hhi := hnorm.eventually (lt_mem_nhds (show E/2 < E by linarith only [hE]))
    have hlo := hlog.eventually (gt_mem_nhds (show 0 < E/2 by positivity))
    filter_upwards [he,hhi,hlo,eventually_gt_atTop (0:ℕ)] with n he' hh hl hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hlogInv : log (1/(e n)) = E*(n:ℝ)-r n := by
      rw [he',one_div,log_inv,log_exp]
      ring
    have hk : log (n:ℝ)/(n:ℝ) ≤ (E*(n:ℝ)-r n)/n := by
      change log (n:ℝ)/(n:ℝ) < E/2 at hl
      exact hl.le.trans hh.le
 
    have hk'' : log (n:ℝ) ≤ E*(n:ℝ)-r n := (div_le_div_iff_of_pos_right hn').mp hk
    unfold scale
    rw [hlogInv,max_eq_right hk'']

theorem exponentialError_of_uniform (W : X → Y → ℝ) (hU : uniformExpansion W) :
    exponentialError W := by
  intro hw E hE e r hr he
  have H := errorRate_of_exponential hE.1 hr he
  obtain ⟨he0,hscale,hrate⟩ := H
  let η := (cOne W-E)/2
  have hη : η ∈ Set.Ioo (0:ℝ) (cOne W) := by
    unfold η
    exact ⟨by linarith [hE.2],by linarith [hE.1,hE.2]⟩
  have hrate' : E < cOne W-η := by unfold η; linarith [hE.2]
  have hR := hrate.eventually (gt_mem_nhds hrate')
  have he1 := he0.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have hrange : ∀ᶠ n : ℕ in atTop, inRange W (1/2) η n (e n) := by
    filter_upwards [he,he1,hR,eventually_gt_atTop (0:ℕ)] with n he' he₁ hR hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hZ : log (1/(e n)) = E*(n:ℝ)-r n := by rw [he',one_div,log_inv,log_exp]; ring
    exact ⟨he' ▸ exp_pos _,he₁.le,hZ ▸ (div_lt_iff₀ hn').mp hR |>.le⟩
  have h := expansion_along W hU hw (by norm_num : (1/2:ℝ) ∈ Set.Ioo 0 1) hη hrange
  have hA : (fun n : ℕ => scale n (e n)) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
    refine IsBigO.of_bound (cOne W-η) ?_
    filter_upwards [scale_eventually_linear_bound W hη.2,hrange,log_nat_tendsto_atTop.eventually_ge_atTop 1]
      with n hn he' hlog
    have h := hn (1/2) (e n) he'
    have ha : 0 ≤ scale n (e n) := zero_le_one.trans (hlog.trans (le_max_left _ _))
    have hnp : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simpa only [Real.norm_eq_abs,abs_of_nonneg hnp,abs_of_nonneg ha] using h
  have hc := h.trans_isBigO hA
  let C := capacity W / cOne W
  have hsmall : (fun n : ℕ => capacity W * (e n/(1-e n))) =o[atTop] (fun _ : ℕ => (1:ℝ)) := by
    apply (isLittleO_iff_tendsto (fun _ h => (one_ne_zero h).elim)).mpr
    have hk := he0.div ((tendsto_const_nhds (x := (1:ℝ))).sub he0) (by norm_num)
    simpa only [sub_zero,zero_div,div_one,mul_zero,Pi.div_apply] using hk.const_mul (capacity W)
  have hterm : (fun n : ℕ => capacity W*(e n/(1-e n))*n) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
    simpa only [one_mul] using hsmall.mul_isBigO (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop)
  have hr' := hr.const_mul_left C
  have hrest := (hterm.add hr')
  have hsum := hc.add hrest
  refine hsum.congr' ?_ (Filter.EventuallyEq.rfl)
  filter_upwards [hscale,he1] with n hn he'
  have hd : 1-e n ≠ 0 := by linarith only [he']
  unfold center
  rw [hn]
  unfold C
  field_simp [hd,show cOne W ≠ 0 from
    (hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)).ne']
  <;> ring


theorem moderateDeviations_of_uniform (W : X → Y → ℝ) (hU : uniformExpansion W) :
    moderateDeviations W := by
  intro hw r e hrpos hr0 hback hepos hzsmall
  let U := fun n : ℕ => (n:ℝ)*r n
  let Z := fun n : ℕ => log (1/e n)
  let q := cOne W/capacity W
  have hc := hw.2.1
  have hc1 := hc.trans (capacity_lt_cOne hw.1 hc hw.2.2)
  have hq : 0 < q := div_pos hc1 hc
  have hUpos : ∀ᶠ n in atTop, 0 < U n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact mul_pos (by exact_mod_cast hn) (hrpos n hn)
  have hlog1 := log_nat_tendsto_atTop.eventually_ge_atTop (1:ℝ)
  have hUtop : Tendsto U atTop atTop := by
    refine (hback.atTop_mul_atTop₀ log_nat_tendsto_atTop).congr' ?_
    filter_upwards [hlog1] with n hn
    exact div_mul_cancel₀ _ (zero_lt_one.trans_le hn).ne'
  have hlogDiv : Tendsto (fun n : ℕ => log n/U n) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp hback
    change Tendsto (fun n : ℕ => ((n:ℝ)*r n/log n)⁻¹) atTop (𝓝 0) at h
    simpa only [U,inv_div] using h
  have hZratio : Tendsto (fun n => Z n/U n) atTop (𝓝 q) := by
    have h : (fun n => Z n-q*U n) =o[atTop] U := by
      convert hzsmall using 1
      funext n
      unfold U Z q
      ring
    have hh := h.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := q))
    simp only [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hUpos] with n hn
    change (Z n-q*U n)/U n+q = Z n/U n
    rw [sub_div,mul_div_cancel_right₀ _ hn.ne',sub_add_cancel]
  have hZtop : Tendsto Z atTop atTop := by
    refine (hZratio.pos_mul_atTop hq hUtop).congr' ?_
    filter_upwards [hUpos] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hZoverN : Tendsto (fun n : ℕ => Z n/n) atTop (𝓝 0) := by
    have h := hZratio.mul hr0
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hUpos] with n hn
    change Z n / ((n:ℝ)*r n) * r n = _
    have hr' : r n ≠ 0 := by
      intro hz
      change 0 < (n:ℝ)*r n at hn
      simp [hz] at hn
    rw [div_mul_eq_mul_div,mul_comm (n:ℝ) (r n),mul_comm (Z n) (r n),mul_div_mul_left _ _ hr']
  have heZ : ∀ n, 0 < e n → e n = exp (-Z n) := by
    intro n hn
    unfold Z
    rw [one_div,log_inv,neg_neg,exp_log hn]
  have he0 : Tendsto e atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hZtop)).congr'
      (hepos.mono fun n hn => (heZ n hn).symm)
  have heSmall := he0.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have hdom : ∀ᶠ n : ℕ in atTop, 2*log n ≤ Z n := by
    filter_upwards [hUpos,hlogDiv.eventually (gt_mem_nhds (show 0 < q/4 by positivity)),
      hZratio.eventually (lt_mem_nhds (show q/2 < q by linarith only [hq]))]
      with n hu hl hz
    have hh : 2*log n/U n ≤ Z n/U n := by
      have hl' : log n/U n < q/4 := hl
      rw [mul_div_assoc]
      linarith only [hl',hz]
    exact (div_le_div_iff_of_pos_right hu).mp hh
  have hscale : ∀ᶠ n in atTop, scale n (e n) = Z n := by
    filter_upwards [hdom,hlog1] with n hn hl
    exact max_eq_right (by linarith only [hn,hl])
  let η := cOne W/2
  have hη : η ∈ Set.Ioo (0:ℝ) (cOne W) := ⟨div_pos hc1 (by norm_num),by unfold η; linarith⟩
  have hden := sub_pos.mpr hη.2
  have hrange : ∀ᶠ n in atTop, inRange W (1/2) η n (e n) := by
    filter_upwards [hepos,heSmall,hZoverN.eventually (gt_mem_nhds hden),
      eventually_gt_atTop (0:ℕ)] with n hn he' hZ hn'
    have hZ' : Z n/(n:ℝ) < cOne W-η := hZ
    exact ⟨hn,he'.le,((div_lt_iff₀ (show (0:ℝ) < n by exact_mod_cast hn')).mp hZ').le⟩
  have h := expansion_along W hU hw (by norm_num : (1/2:ℝ) ∈ Set.Ioo 0 1) hη hrange
  have hAO : (fun n => scale n (e n)) =O[atTop] U := by
    refine IsBigO.of_bound (q+1) ?_
    filter_upwards [hscale,hUpos,hlog1,hdom,hZratio.eventually (gt_mem_nhds
      (show q<q+1 by linarith))] with n hs hU hl hd hZ
    have hZp : 0 ≤ Z n := by linarith only [hd,hl]
    have hZ' : Z n/U n < q+1 := hZ
    simpa only [hs,Real.norm_eq_abs,abs_of_nonneg hZp,abs_of_nonneg hU.le] using
      ((div_lt_iff₀ hU).mp hZ').le
  have hcent := h.trans_isBigO hAO
  have hU1 : ∀ᶠ n in atTop, 1 ≤ U n := hUtop.eventually_ge_atTop 1
  have hErrTerm : (fun n : ℕ => capacity W*(n:ℝ)*e n/(1-e n)) =o[atTop] U := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · have hInv := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      change Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) at hInv
      have hUpper : Tendsto (fun n : ℕ => (2*capacity W)*(n:ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using hInv.const_mul (2*capacity W)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      · filter_upwards [hepos, heSmall, hUpos] with n hp he' hUn
        exact div_nonneg (div_nonneg (by positivity) (by linarith)) hUn.le
      · filter_upwards [hepos,heSmall,hU1,hdom,eventually_gt_atTop (0:ℕ)] with n hp he' hu hd hn
        have hn' : (0:ℝ) < n := by exact_mod_cast hn
        have hden' : 0 < 1-e n := by linarith
        have heN : e n ≤ ((n:ℝ)^2)⁻¹ := by
          rw [heZ n hp, ← rpow_natCast, ← rpow_neg hn'.le, rpow_def_of_pos hn']
          apply exp_le_exp.mpr
          have hd' : 2*log (n:ℝ) ≤ Z n := hd
          change -(Z n) ≤ log (n:ℝ) * (-2:ℝ)
          linarith only [hd']
        have ht : capacity W*(n:ℝ)*e n ≤ capacity W*(n:ℝ)⁻¹ := by
          have h := mul_le_mul_of_nonneg_left heN (mul_nonneg hc.le hn'.le)
          convert h using 1
          field_simp
        calc
          _ ≤ capacity W*n*e n/(1-e n) := by
            apply (div_le_iff₀ (zero_lt_one.trans_le hu)).mpr
            exact le_mul_of_one_le_right (by positivity) hu
          _ ≤ (capacity W*(n:ℝ)⁻¹)/(1/2) := by
            exact (div_le_div_of_nonneg_right ht hden'.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [he']))
          _ = _ := by ring
    · exact hUpos.mono fun _ hn hz => (hn.ne' hz).elim
  let k := capacity W/cOne W
  have hrem : (fun n => Z n-q*U n) =o[atTop] U := by
    convert hzsmall using 1
    funext n
    unfold U Z q
    ring
  have h := hcent.add (hErrTerm.add (hrem.const_mul_left (-k)))
  refine h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hscale,heSmall] with n hn he'
  have hden' : 1-e n ≠ 0 := by linarith only [he']
  unfold center
  rw [hn]
  unfold U k q
  field_simp [hden',hc.ne',hc1.ne']
  <;> ring

end VLF
