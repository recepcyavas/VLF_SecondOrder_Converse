module

public import VLFProof.FirstOrderPolarProofs
public import VLFProof.LengthPotentialProofs
public import VLFProof.ThresholdProofs

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A normalized limit is the little-o remainder after subtracting its leading term. -/
theorem littleO_sub_mul_of_ratio {f l : ℕ → ℝ} {c : ℝ}
    (hl : ∀ᶠ j in atTop, l j ≠ 0) (h : Tendsto (fun j => f j/l j) atTop (𝓝 c)) :
    (fun j => f j-c*l j) =o[atTop] l := by
  apply (isLittleO_iff_tendsto' (hl.mono fun j hj h0 => (hj h0).elim)).mpr
  have h' := h.sub (tendsto_const_nhds (x := c))
  simp only [sub_self] at h'
  refine h'.congr' ?_
  filter_upwards [hl] with j hj
  exact (by rw [sub_div,mul_div_cancel_right₀ _ hj] :
    (f j-c*l j)/l j = f j/l j-c).symm

theorem ratio_tendsto_of_littleO_sub_mul {f l : ℕ → ℝ} {c : ℝ}
    (hl : ∀ᶠ j in atTop, l j ≠ 0) (h : (fun j => f j-c*l j) =o[atTop] l) :
    Tendsto (fun j => f j/l j) atTop (𝓝 c) := by
  have h' := h.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := c))
  simp only [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [hl] with j hj
  rw [sub_div,mul_div_cancel_right₀ _ hj,sub_add_cancel]

theorem secondOrder_fano_ratio {W : X → Y → ℝ} {e : ℝ} {s : Family X Y}
    (h : secondOrder W e s) :
    Tendsto (fun j => fanoDeficit W (s.N j) (s.M j) e / log (s.N j))
      atTop (𝓝 ((1-e)*(capacity W/cOne W))) := by
  let l := fun j => log (s.N j)
  let c := (1-e)*(capacity W/cOne W)
  let R := fun j => log (s.M j) - (capacity W*s.N j/(1-e) - capacity W/cOne W*l j)
  have hR : R =o[atTop] l := h.2.2
  have ht : Tendsto l atTop atTop := tendsto_log_atTop.comp h.1.2.2.2.2.1
  have hInv := tendsto_inv_atTop_zero.comp ht
  have hconst : Tendsto (fun j => binEntropy e/l j) atTop (𝓝 0) := by
    change Tendsto (fun j => (l j)⁻¹) atTop (𝓝 0) at hInv
    simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (binEntropy e)
  have h' := ((tendsto_const_nhds (x := c)).add hconst).sub (hR.tendsto_div_nhds_zero.const_mul (1-e))
  simp only [add_zero,mul_zero,sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with j hj
  change c + binEntropy e/l j - (1-e)*(R j/l j) = fanoDeficit W (s.N j) (s.M j) e/l j
  unfold fanoDeficit R c
  field_simp [hj.ne',(sub_pos.mpr h.1.2.2.1.2).ne']
  <;> ring

theorem saturation_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W) :
    saturation W := by
  intro e s h
  dsimp only
  let l := fun j => log (s.N j)
  let r := fun j => radius (l j)
  let d := s.code
  let C := capacity W
  let C1 := cOne W
  let A := (1-e)*(C/C1)
  let Δ := fun j => fanoDeficit W (s.N j) (s.M j) e
  let S := fun j => deficit W (d j)
  let Lo := fun j => lowGap W (d j) (r j)
  let Hi := fun j => highGap W (d j) (r j)
  have hfo := h.1
  have hw : mainChannel W := ⟨hfo.1,hfo.2.1,h.2.1⟩
  have hc : 0 < C := hw.2.1
  have hc1 : 0 < C1 := hc.trans (capacity_lt_cOne hw.1 hc hw.2.2)
  have he := hfo.2.2.1
  have hValid (j : ℕ) : valid W (d j) (s.N j) e := hfo.2.2.2.1 j
  have hN := hfo.2.2.2.2.1
  have ht : Tendsto l atTop atTop := tendsto_log_atTop.comp hN
  have hl := ht.eventually_gt_atTop 0
  have hln := hl.mono fun _ h => h.ne'
  have hInv := tendsto_inv_atTop_zero.comp ht
  change Tendsto (fun j => (l j)⁻¹) atTop (𝓝 0) at hInv
  have hradius := (thresholdLimits_proof W) hw
  have hr := ht.eventually hradius.1
  have hcost := hradius.2.1.comp ht
  change Tendsto (fun j => cost X (r j)) atTop (𝓝 0) at hcost
  have hpen := (hradius.2.2.comp_tendsto ht).tendsto_div_nhds_zero
  change Tendsto (fun j => penalty W (r j)/l j) atTop (𝓝 0) at hpen
  have hSize := firstOrder_eventually_size hfo
  have hDomain : ∀ᶠ j in atTop, 3 ≤ s.M j ∧ 1 < l j ∧ r j ∈ Set.Ioo (0:ℝ) (1/2) ∧
      cost X (r j) < C := by
    filter_upwards [hSize,ht.eventually_gt_atTop 1,hr] with j hM hL hr'
    exact ⟨hM.1,hL,hr'.1,hr'.2⟩
  have hDelta := secondOrder_fano_ratio h
  have hA : 0 < A := mul_pos (sub_pos.mpr he.2) (div_pos hc hc1)
  let c := C/(1-e)/2
  have hc' : 0 < c := half_pos (div_pos hc (sub_pos.mpr he.2))
  obtain ⟨K,hK,hLP⟩ := (lengthPotential_proof W hEJS hsib) hw e he c (A+1) hc' (by positivity)
  have hLBound :
      ∀ᶠ j in atTop,
        0 < polarMoment W (d j) ∧ polarMoment W (d j) ≤ K*l j/s.N j ∧
        (1-e)*l j - K*log (l j) ≤ terminalL W (d j) := by
    have hWidth := (firstOrder_width_ratio hfo).eventually (lt_mem_nhds
      (show c < C/(1-e) by unfold c; linarith only [div_pos hc (sub_pos.mpr he.2)]))
    have hD := hDelta.eventually (gt_mem_nhds (show A < A+1 by linarith))
    filter_upwards [hN.eventually hLP,hWidth,hD,hDomain] with j hj hW hD hDom
    have hWidth' : c < width (s.M j)/s.N j := hW
    have hD' : Δ j/l j < A+1 := hD
    exact hj e ⟨he.1.le,le_rfl⟩ (s.M j) (d j) (hValid j) hDom.1
      ((lt_div_iff₀ (hValid j).1).mp hWidth').le
      ((div_lt_iff₀ (zero_lt_one.trans hDom.2.1)).mp hD').le
  have hPol : (fun j => polarMoment W (d j)) =O[atTop] fun j => l j/s.N j := by
    apply IsBigO.of_bound K
    filter_upwards [hLBound,hl] with j hL hp
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hL.1.le,abs_of_nonneg (div_nonneg hp.le (hValid j).1.le)]
    simpa only [mul_div_assoc] using hL.2.1
  have hDef : ∀ᶠ j in atTop, S j ≤ Δ j ∧
      C*(s.N j - mean W (d j)) ≤ Δ j-S j := by
    filter_upwards [hSize] with j hj
    have hf := deficitIdentity_proof W hw.1 (s.M j) (d j) (s.N j) e (hValid j) hj.1 hj.2
    exact ⟨hf.2.2.2,by linarith only [hf.1,hf.2.1]⟩
  have hLog := ((isLittleO_log_id_atTop.comp_tendsto ht).const_mul_left K).tendsto_div_nhds_zero
  change Tendsto (fun j => K*log (l j)/l j) atTop (𝓝 0) at hLog
  have hInit : Tendsto (fun j => initialL (s.M j)/l j) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => log 2/l j) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (log 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [hSize,hl] with j hj hL
      have hM : (s.M j:ℝ) > 1 := by exact_mod_cast (show 1 < s.M j by omega)
      have hi : 0 ≤ initialL (s.M j) := by
        unfold initialL
        apply log_nonneg
        exact (le_div_iff₀ (sub_pos.mpr hM)).mpr (by linarith)
      exact div_nonneg hi hL.le
    · filter_upwards [hSize,hl] with j hj hL
      exact div_le_div_of_nonneg_right (initialL_le_log_two (by omega : 2 ≤ s.M j)) hL.le
  let Lower := fun j => (1-e)-K*log (l j)/l j-initialL (s.M j)/l j-penalty W (r j)/l j
  have hlo : Tendsto Lower atTop (𝓝 (1-e)) := by
    simpa only [sub_zero] using (((tendsto_const_nhds (x := 1-e)).sub hLog).sub hInit).sub hpen
  let g := fun j => (C-cost X (r j))/C1
  have hg : Tendsto g atTop (𝓝 (C/C1)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := C)).sub hcost).div_const C1
  have h_S : Tendsto (fun j => S j/l j) atTop (𝓝 A) := by
    have hLower : Tendsto (fun j => g j*Lower j) atTop (𝓝 A) := by
      simpa only [A,mul_comm (C/C1)] using hg.mul hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hDelta
    · filter_upwards [hDomain,hLBound] with j hD hL
      have hl' : 0 < l j := zero_lt_one.trans hD.2.1
      have hin := (driftComparison_proof W hEJS) hw (s.M j) (d j) hD.1
        (hValid j).2.2.1 |>.2 (r j) hD.2.2.1 hD.2.2.2
      have hh : Lower j*l j ≤ terminalL W (d j)-initialL (s.M j)-penalty W (r j) := by
        unfold Lower
        field_simp
        nlinarith only [hL.2.2]
      apply (le_div_iff₀ hl').mpr
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hh.trans (le_max_left _ _))
        (div_nonneg (sub_pos.mpr hD.2.2.2).le hc1.le)).trans hin
    · filter_upwards [hDef,hl] with j hD hl'
      exact div_le_div_of_nonneg_right hD.1 hl'.le
  have hReg : ∀ᶠ j in atTop, 0 ≤ Lo j ∧ Lo j ≤ penalty W (r j) ∧
      terminalL W (d j)-initialL (s.M j) ≤ Lo j+Hi j ∧
      Hi j/C1 ≤ confTime W (d j) (r j) ∧
      confTime W (d j) (r j) ≤ S j/(C-cost X (r j)) := by
    filter_upwards [hDomain] with j hD
    obtain ⟨ho,hb,hpot,hg1,hg2,_⟩ := (stoppedDrifts_proof W hEJS) hw (s.M j) (d j)
      hD.1 (hValid j).2.2.1 |>.2.2.2 (r j) hD.2.2.1 hD.2.2.2
    exact ⟨ho,hb,hpot,hg1,hg2⟩
  have hLo : Tendsto (fun j => Lo j/l j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpen
    · filter_upwards [hReg,hl] with j hR hL
      exact div_nonneg hR.1 hL.le
    · filter_upwards [hReg,hl] with j hR hL
      exact div_le_div_of_nonneg_right hR.2.1 hL.le
  have hHi : Tendsto (fun j => Hi j/l j) atTop (𝓝 (1-e)) := by
    have hLower := (((tendsto_const_nhds (x := 1-e)).sub hLog).sub hInit).sub hLo
    simp only [sub_zero] at hLower
    have hD := (tendsto_const_nhds (x := C)).sub hcost
    simp only [sub_zero] at hD
    have hUpper := ((h_S.div hD hc.ne').const_mul C1)
    have hEq : C1*(A/C) = 1-e := by
      unfold A
      field_simp [hc.ne',hc1.ne']
      <;> ring
    rw [hEq] at hUpper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper
    · filter_upwards [hReg,hLBound,hl] with j hr hL hl'
      apply (le_div_iff₀ hl').mpr
      have hi : ((1-e)-K*log (l j)/l j-initialL (s.M j)/l j-Lo j/l j)*l j =
          (1-e)*l j-K*log (l j)-initialL (s.M j)-Lo j := by
        field_simp
      rw [hi]
      linarith only [hr.2.2.1,hL.2.2]
    · filter_upwards [hReg,hDomain,hl] with j hr hD hl'
      change Hi j/l j ≤ C1*((S j/l j)/(C-cost X (r j)))
      rw [div_right_comm (S j),← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hl').mpr
      have hh := (div_le_iff₀ hc1).mp (hr.2.2.2.1.trans hr.2.2.2.2)
      simpa only [mul_comm C1] using hh
  refine ⟨hDomain,littleO_sub_mul_of_ratio hln hDelta,hPol,
    littleO_sub_mul_of_ratio hln h_S,?_,littleO_sub_mul_of_ratio hln hHi⟩
  simpa only [zero_mul,sub_zero] using littleO_sub_mul_of_ratio hln hLo

end VLF
