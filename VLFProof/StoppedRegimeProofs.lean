module

public import VLFProof.PotentialGrowthProofs
public import VLFProof.AccumulatedProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem highLoss_eq_finite {W : X → Y → ℝ} (hw : mainChannel W)
    {M : ℕ} {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d) (r : ℝ) :
    highLoss W d r = accumulated W d (fun p P => flag (high r p) * (cOne W - ejsReal p P)) := by
  apply accumulated_congr_history
  intro n u y
  have hp := ((supportFacts_proof W hw.1).2 hw.2.2).2.2 M d hM hd n u y
  have hP : IsChannel (rowsAt W d n u y) := fun _ => hw.1.2.2 _
  have hS : sameSupport (rowsAt W d n u y) :=
    fun _ _ => (finiteCOne_iff_sameSupport W).mp hw.2.2 _ _
  simp only [atHistory,ejs_eq_real_of_support hp hP hS,EReal.toReal_coe]

theorem stoppedDrifts_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) : stoppedDrifts W := by
  intro hw M d hM hd
  have hM2 : 2 ≤ M := by omega
  obtain ⟨hLam,_,hinterior⟩ := (supportFacts_proof W hw.1).2 hw.2.2
  have hc : 0 < cOne W := hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)
  have hI (n : ℕ) (u : Fin 3) (y : Hist Y n) :
      atHistory mutualInfoOf W d n u y ∈ Set.Icc 0 (capacity W) := by
    have h := (oneStepShannon_proof W) hw.1 M (rho W d n u y)
      (fun m => d.enc n (u,m) y) (hinterior M d hM2 hd n u y).1
    exact ⟨h.2.2.1,h.2.2.2⟩
  have hS (n : ℕ) (u : Fin 3) (y : Hist Y n) :=
    (oneStepDrifts_proof W hEJS) hw M (rho W d n u y)
      (fun m => d.enc n (u,m) y) (hinterior M d hM2 hd n u y)
  have hgap (n : ℕ) (u : Fin 3) (y : Hist Y n) :
      atHistory gap W d n u y ∈ Set.Icc 0 (cOne W) := by
    refine ⟨(hS n u y).2.2.2.1,?_⟩
    exact (sub_le_self _ (hI n u y).1).trans (hS n u y).2.2.2.2.1
  have hE (n : ℕ) (u : Fin 3) (y : Hist Y n) :
      atHistory ejsReal W d n u y ∈ Set.Icc 0 (cOne W) := by
    refine ⟨?_,(hS n u y).2.2.2.2.1⟩
    exact (hI n u y).1.trans (sub_nonneg.mp (hgap n u y).1)
  have hgInt : integrable W d (stopped W d gap) :=
    stopped_integrable_of_history_bound hw.1.2.2 hd (fun n u y => by
      rw [abs_of_nonneg (hgap n u y).1]; exact (hgap n u y).2)
  refine ⟨stopped_integrable_of_history_bound hw.1.2.2 hd (fun n u y => by
      rw [abs_of_nonneg (hE n u y).1]; exact (hE n u y).2), hgInt,
    stopped_square_change_le_one hw.1 hd, ?_⟩
  intro r hr hcost
  let Lg := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => flag (¬ high r p) * gap p P
  let Hg := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => flag (high r p) * gap p P
  let Cnt := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => flag (high r p)
  let Def := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => capacity W - mutualInfoOf p P
  let Sq := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => change p P square
  let Hloss := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => Cnt p P * (cOne W - ejsReal p P)
  let Hinfo := fun (p : Fin M → ℝ) (P : Fin M → Y → ℝ) => Cnt p P * mutualInfoOf p P
  have hLg : integrable W d (stopped W d Lg) :=
    stopped_integrable_of_history_bound hw.1.2.2 hd (K := cOne W) (fun n u y => by
      by_cases h : high r (rho W d n u y)
      · simp [Lg,atHistory,flag,h,hc.le]
      · simpa only [atHistory,Lg,flag,ite_eq_left h,one_mul,
          abs_of_nonneg (hgap n u y).1] using (hgap n u y).2)
  have hHg : integrable W d (stopped W d Hg) :=
    stopped_integrable_of_history_bound hw.1.2.2 hd (K := cOne W) (fun n u y => by
      by_cases h : high r (rho W d n u y)
      · simpa only [atHistory,Hg,flag,ite_eq_left h,one_mul,
          abs_of_nonneg (hgap n u y).1] using (hgap n u y).2
      · simp [Hg,atHistory,flag,h,hc.le])
  have hcnt : integrable W d (stopped W d Cnt) :=
    stopped_integrable_of_history_bound hw.1.2.2 hd (K := 1) (fun n u y => by
      by_cases h : high r (rho W d n u y) <;> simp [Cnt,atHistory,flag,h])
  have hdef : integrable W d (stopped W d Def) :=
    stopped_integrable_of_history_bound hw.1.2.2 hd (K := capacity W) (fun n u y => by
      have hi := hI n u y
      change |capacity W - atHistory mutualInfoOf W d n u y| ≤ capacity W
      rw [abs_of_nonneg (sub_nonneg.mpr hi.2)]
      exact sub_le_self _ hi.1)
  have hsq (n : ℕ) (u : Fin 3) (y : Hist Y n) : atHistory Sq W d n u y ∈ Set.Icc 0 1 := by
    refine ⟨(hS n u y).2.2.2.2.2.2.1,?_⟩
    let p := rho W d n u y
    let P := rowsAt W d n u y
    have hp := (hinterior M d hM2 hd n u y).1
    have hP : IsChannel P := fun j => hw.1.2.2 _
    have hq := outDist_isPMF hp hP
    change change p P square ≤ 1
    unfold change updateAvg expect
    refine (sub_le_self _ (square_bounds hp).1).trans ?_
    calc
      _ ≤ ∑ z, outDist p P z := Finset.sum_le_sum fun z _ =>
        mul_le_of_le_one_left (hq.nonneg z) (square_bounds (posterior_isChannel hp hP z)).2
      _ = _ := hq.sum_eq_one
  have hsqInt : integrable W d (stopped W d Sq) :=
    stopped_integrable_of_history_bound hw.1.2.2 hd (K := 1) (fun n u y => by
      rw [abs_of_nonneg (hsq n u y).1]; exact (hsq n u y).2)
  have hpen : 0 ≤ penalty W r := by
    have hrpos := hr.1
    unfold penalty
    positivity
  have hsum : terminalL W d - initialL M = lowGap W d r + highGap W d r := by
    rw [(stopped_potential_identity hw hEJS hM2 hd).2]
    change accumulated W d gap = accumulated W d Lg + accumulated W d Hg
    rw [← accumulated_add hLg hHg]
    apply accumulated_congr_history
    intro n u y
    by_cases h : high r (rho W d n u y) <;> simp [atHistory,Lg,Hg,flag,h]
  refine ⟨?_,?_,hsum.le,?_,?_,?_⟩
  · exact accumulated_nonneg_history hw.1.2.2 hd (f := Lg) (fun n u y =>
      mul_nonneg (by unfold flag; split <;> norm_num) (hgap n u y).1)
  · have h := accumulated_mono_history hw.1.2.2 hd hLg
      (stopped_integrable_const_mul (penalty W r) hsqInt) (fun n u y => by
        by_cases h : high r (rho W d n u y)
        · have hpos := mul_nonneg hpen (hsq n u y).1
          simpa only [atHistory,Lg,flag,ite_eq_right (not_not_intro h),zero_mul] using hpos
        · have hh := ((hS n u y).2.2.2.2.2.2.2 r hr).1 h
          change atHistory gap W d n u y ≤ penalty W r * atHistory Sq W d n u y at hh
          simpa only [atHistory,Lg,flag,ite_eq_left h,one_mul,Sq] using hh)
    rw [accumulated_const_mul] at h
    exact h.trans (mul_le_of_le_one_right hpen (stopped_square_change_le_one hw.1 hd))
  · apply (div_le_iff₀ hc).mpr
    have h := accumulated_mono_history hw.1.2.2 hd hHg
      (stopped_integrable_const_mul (cOne W) hcnt) (fun n u y => by
        by_cases h : high r (rho W d n u y) <;>
          simp [atHistory,Hg,Cnt,flag,h,(hgap n u y).2])
    rw [accumulated_const_mul,mul_comm (cOne W)] at h
    exact h
  · have hsub := sub_pos.mpr hcost
    apply (le_div_iff₀ hsub).mpr
    have h := accumulated_mono_history hw.1.2.2 hd
      (stopped_integrable_const_mul (capacity W-cost X r) hcnt) hdef (fun n u y => by
        by_cases h : high r (rho W d n u y)
        · have hh := ((hS n u y).2.2.2.2.2.2.2 r hr).2 h
          change atHistory mutualInfoOf W d n u y ≤ cost X r at hh
          simpa [atHistory,Cnt,Def,flag,h] using sub_le_sub_left hh (capacity W)
        · have hh := sub_nonneg.mpr (hI n u y).2
          simpa [atHistory,Cnt,Def,flag,h] using hh)
    rw [accumulated_const_mul,mul_comm (capacity W-cost X r)] at h
    exact h
  · have hHL : integrable W d (stopped W d Hloss) :=
      stopped_integrable_of_history_bound hw.1.2.2 hd (K := cOne W) (fun n u y => by
        have he := hE n u y
        have hb : |cOne W - atHistory ejsReal W d n u y| ≤ cOne W := by
          rw [abs_of_nonneg (sub_nonneg.mpr he.2)]
          exact sub_le_self _ he.1
        by_cases h : high r (rho W d n u y)
        · simpa [atHistory,Hloss,Cnt,flag,h] using hb
        · simp [atHistory,Hloss,Cnt,flag,h,hc.le])
    have hHI : integrable W d (stopped W d Hinfo) :=
      stopped_integrable_of_history_bound hw.1.2.2 hd (K := capacity W) (fun n u y => by
        have hi := hI n u y
        by_cases h : high r (rho W d n u y) <;>
          simp [atHistory,Hinfo,Cnt,flag,h,hw.2.1.le,abs_of_nonneg hi.1,hi.2])
    rw [highLoss_eq_finite hw hM2 hd r]
    change cOne W * accumulated W d Cnt - accumulated W d Hg =
      accumulated W d Hloss + accumulated W d Hinfo
    rw [← accumulated_const_mul,← accumulated_sub (stopped_integrable_const_mul _ hcnt) hHg,
      ← accumulated_add hHL hHI]
    apply accumulated_congr_history
    intro n u y
    simp only [atHistory,Cnt,Hg,Hloss,Hinfo,gap]
    ring

theorem driftComparison_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) : driftComparison W := by
  -- The lower bound uses the channel gap and nonnegativity of the accumulated capacity deficit.
  intro hw
  exact driftComparison_of_stoppedDrifts W (stoppedDrifts_proof W hEJS)
    (fun hw' _ _ hM hd => (stopped_potential_identity hw' hEJS (by omega) hd).1)
    (fun hc hf => hc.trans (capacity_lt_cOne hw.1 hc hf))
    (fun hw' _ _ hd => deficit_nonneg hw' hd) hw

end VLF

