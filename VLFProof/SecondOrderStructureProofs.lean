module

public import VLFProof.SecondOrderSaturationProofs
public import VLFProof.TimeLimitsProofs

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Classical Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The two high-posterior deficiencies and the decomposition of the stopped capacity deficit. -/
theorem regime_deficiencies {W : X → Y → ℝ} (hw : mainChannel W) (hEJS : ejsInput Y)
    {M : ℕ} (hM : 2 ≤ M) {d : Code X Y M} (hd : regular W d) (r : ℝ) :
    0 ≤ highLoss W d r ∧ 0 ≤ highInfo W d r ∧
      deficit W d = lowLoss W d r + (capacity W * confTime W d r - highInfo W d r) := by
  rw [highLoss_eq_finite hw hM hd r]
  have hInterior := ((supportFacts_proof W hw.1).2 hw.2.2).2.2 M d hM hd
  have hI (n : ℕ) (u : Fin 3) (y : Hist Y n) :
      atHistory mutualInfoOf W d n u y ∈ Set.Icc 0 (capacity W) :=
    let h := (oneStepShannon_proof W) hw.1 M (rho W d n u y)
      (fun m => d.enc n (u,m) y) (hInterior n u y).1
    ⟨h.2.2.1,h.2.2.2⟩
  have hE (n : ℕ) (u : Fin 3) (y : Hist Y n) : atHistory ejsReal W d n u y ≤ cOne W :=
    ((oneStepDrifts_proof W hEJS) hw M (rho W d n u y)
      (fun m => d.enc n (u,m) y) (hInterior n u y)).2.2.2.2.1
  let lo := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => flag (¬high r p)*(capacity W-mutualInfoOf p P)
  let hi := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => flag (high r p)*mutualInfoOf p P
  let cnt := fun (p : Fin M → ℝ) (_ : Fin M → Y → ℝ) => flag (high r p)
  have hlo : integrable W d (stopped W d lo) := by
    apply stopped_integrable_of_history_bound hw.1.2.2 hd (K := capacity W)
    intro n u y
    have h := hI n u y
    have hb : |capacity W-atHistory mutualInfoOf W d n u y| ≤ capacity W := by
      rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
      exact sub_le_self _ h.1
    by_cases hh : high r (rho W d n u y)
    · simp [lo,atHistory,flag,hh,hw.2.1.le]
    · simpa [lo,atHistory,flag,hh] using hb
  have hhi : integrable W d (stopped W d hi) := by
    apply stopped_integrable_of_history_bound hw.1.2.2 hd (K := capacity W)
    intro n u y
    have h := hI n u y
    by_cases hh : high r (rho W d n u y) <;>
      simp [hi,atHistory,flag,hh,hw.2.1.le,abs_of_nonneg h.1,h.2]
  have hcnt : integrable W d (stopped W d cnt) := by
    apply stopped_integrable_of_history_bound hw.1.2.2 hd (K := 1)
    intro n u y
    rw [show |atHistory cnt W d n u y| = atHistory cnt W d n u y from
      abs_of_nonneg (flag_nonneg _)]
    exact flag_le_one _
  refine ⟨accumulated_nonneg_history hw.1.2.2 hd (fun n u y =>
    mul_nonneg (flag_nonneg _) (sub_nonneg.mpr (hE n u y))),
    accumulated_nonneg_history hw.1.2.2 hd (fun n u y => mul_nonneg (flag_nonneg _) (hI n u y).1),?_⟩
  change accumulated W d (fun p P => capacity W-mutualInfoOf p P) =
    accumulated W d lo + (capacity W * accumulated W d cnt-accumulated W d hi)
  rw [← accumulated_const_mul,← accumulated_sub (stopped_integrable_const_mul _ hcnt) hhi,
    ← accumulated_add hlo (stopped_integrable_sub (stopped_integrable_const_mul _ hcnt) hhi)]
  apply accumulated_congr_history
  intro n u y
  by_cases h : high r (rho W d n u y) <;> simp [atHistory,lo,hi,cnt,flag,h]

theorem secondOrderStructure_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W) :
    secondOrderStructure W := by
  intro e s h
  dsimp only
  let l := fun j => log (s.N j)
  let r := fun j => radius (l j)
  let d := s.code
  let C := capacity W
  let C1 := cOne W
  let A := (1-e)*(C/C1)
  let D := fun j => fanoDeficit W (s.N j) (s.M j) e
  let S := fun j => deficit W (d j)
  let G := fun j => highGap W (d j) (r j)
  let T := fun j => confTime W (d j) (r j)
  let I := fun j => highInfo W (d j) (r j)
  let H := fun j => highLoss W (d j) (r j)
  let L := fun j => lowLoss W (d j) (r j)
  have hw : mainChannel W := ⟨h.1.1,h.1.2.1,h.2.1⟩
  have hc : 0 < C := hw.2.1
  have hc1 : 0 < C1 := hc.trans (capacity_lt_cOne hw.1 hc hw.2.2)
  have hd (j : ℕ) : valid W (d j) (s.N j) e := h.1.2.2.2.1 j
  have hreg (j : ℕ) : regular W (d j) := (hd j).2.2.1
  have ht : Tendsto l atTop atTop := tendsto_log_atTop.comp h.1.2.2.2.2.1
  have hl := ht.eventually_gt_atTop 0
  have hln := hl.mono fun _ hj => hj.ne'
  obtain ⟨hDomain,_,_,hSecond,_,hGap⟩ := saturation_proof W hEJS hsib e s h
  have hS : Tendsto (fun j => S j/l j) atTop (𝓝 A) := ratio_tendsto_of_littleO_sub_mul hln hSecond
  have hG : Tendsto (fun j => G j/l j) atTop (𝓝 (1-e)) := ratio_tendsto_of_littleO_sub_mul hln hGap
  have hD : Tendsto (fun j => D j/l j) atTop (𝓝 A) := secondOrder_fano_ratio h
  have hBudget : Tendsto (fun j => (s.N j-mean W (d j))/l j) atTop (𝓝 0) := by
    have hu := (hD.sub hS).div_const C
    rw [sub_self,zero_div] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hl] with j hlj
      exact div_nonneg (sub_nonneg.mpr (hd j).2.2.2.1) hlj.le
    · filter_upwards [hl,firstOrder_eventually_size h.1] with j hlj hj
      have hf := deficitIdentity_proof W hw.1 (s.M j) (d j) (s.N j) e (hd j) hj.1 hj.2
      have hb : C*(s.N j-mean W (d j)) ≤ D j-S j := by
        have heq := hf.1
        change D j = C*(s.N j-mean W (d j))+S j+_ at heq
        linarith only [heq,hf.2.1]
      rw [← sub_div,div_right_comm]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hb)) hlj.le
  have hOcc : ∀ᶠ j in atTop, G j/C1 ≤ T j ∧ T j ≤ S j/(C-cost X (r j)) ∧
      C1*T j-G j = H j+I j := by
    filter_upwards [hDomain] with j hj
    exact ((stoppedDrifts_proof W hEJS) hw (s.M j) (d j) hj.1 (hreg j)
      |>.2.2.2 (r j) hj.2.2.1 hj.2.2.2).2.2.2
  have hCost := ((thresholdLimits_proof W) hw).2.1.comp ht
  have hT : Tendsto (fun j => T j/l j) atTop (𝓝 ((1-e)/C1)) := by
    have hDen := (tendsto_const_nhds (x := C)).sub hCost
    simp only [sub_zero] at hDen
    have hu := hS.div hDen hc.ne'
    have hCoef : A/C = (1-e)/C1 := by
      unfold A
      field_simp [hc.ne',hc1.ne']
    rw [hCoef] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hG.div_const C1) hu
    · filter_upwards [hl,hOcc] with j hj ho
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right ho.1 hj.le
    · filter_upwards [hl,hOcc] with j hj ho
      change T j/l j ≤ (S j/l j)/(C-cost X (r j))
      rw [div_right_comm (S j)]
      exact div_le_div_of_nonneg_right ho.2.1 hj.le
  have hReg : ∀ᶠ j in atTop, 0 ≤ H j ∧ 0 ≤ I j ∧ S j = L j+(C*T j-I j) := by
    filter_upwards [hDomain] with j hj
    exact regime_deficiencies hw hEJS (by omega) (hreg j) (r j)
  have hTotal := (hT.const_mul C1).sub hG
  have hEq : C1*((1-e)/C1)-(1-e) = 0 := by field_simp [hc1.ne'] <;> ring
  rw [hEq] at hTotal
  have hSmall (f : ℕ → ℝ) (hf : ∀ᶠ j in atTop, 0 ≤ f j ∧ f j ≤ H j+I j) :
      Tendsto (fun j => f j/l j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTotal
    · filter_upwards [hl,hf] with j hj hh
      exact div_nonneg hh.1 hj.le
    · filter_upwards [hl,hf,hOcc] with j hj hh ho
      rw [← mul_div_assoc,← sub_div,ho.2.2]
      exact div_le_div_of_nonneg_right hh.2 hj.le
  have hH := hSmall H (hReg.mono fun _ hj => ⟨hj.1,le_add_of_nonneg_right hj.2.1⟩)
  have hI := hSmall I (hReg.mono fun _ hj => ⟨hj.2.1,le_add_of_nonneg_left hj.1⟩)
  have hL : Tendsto (fun j => L j/l j) atTop (𝓝 0) := by
    have hVal : C*((1-e)/C1) = A := by unfold A; ring
    have hk := hS.sub ((hT.const_mul C).sub hI)
    rw [hVal,sub_zero,sub_self] at hk
    refine hk.congr' ?_
    filter_upwards [hReg] with j hj
    rw [← mul_div_assoc,← sub_div,← sub_div,hj.2.2,add_sub_cancel_right]
  refine ⟨?_,littleO_sub_mul_of_ratio hln hT,?_,?_,?_⟩
  · simpa only [zero_mul,sub_zero] using littleO_sub_mul_of_ratio hln hBudget
  · simpa only [zero_mul,sub_zero] using littleO_sub_mul_of_ratio hln hL
  · simpa only [zero_mul,sub_zero] using littleO_sub_mul_of_ratio hln hI
  · simpa only [zero_mul,sub_zero] using littleO_sub_mul_of_ratio hln hH

theorem optimalCodeStructure_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W) :
    optimalCodeStructure W :=
  ⟨firstOrderStructure_proof W hsib,secondOrderStructure_proof W hEJS hsib⟩

theorem branchMeans_proof (W : X → Y → ℝ) (hsib : sibsonInput W) : branchMeans W := by
  intro e s h
  dsimp only
  obtain ⟨hTerm,hTime⟩ := firstOrderStructure_proof W hsib e s h
  let d := s.code
  have hAmb := hTerm.2.2.1
  have hClear : Tendsto (fun j => prob W (d j) (clearEvent W (d j))) atTop (𝓝 (1-e)) := by
    refine ((tendsto_const_nhds (x := (1:ℝ))).sub hAmb).congr fun j => ?_
    exact (terminal_prob_compl h.1.2.2 (h.2.2.2.1 j).2.2.1 (ambiguous W (d j))).symm
  have he := h.2.2.1
  have h1 := hTime.2.2.1.div hAmb he.1.ne'
  have h2 := hTime.2.2.2.1.div hClear (sub_pos.mpr he.2).ne'
  rw [zero_div] at h1
  refine ⟨h1.congr (fun j => ?_),h2.congr (fun j => ?_)⟩
  · exact div_right_comm _ _ _
  · exact div_right_comm _ _ _

end VLF
