module

public import VLFProof.ChiSquareMomentProofs
public import VLFProof.LogRatioComparisonProofs
public import VLFProof.MixtureRatioProofs
public import VLFProof.HighPosteriorProofs
public import VLFProof.RenyiProofs

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

 
theorem oneMessage_proof (W : X → Y → ℝ) : oneMessage W := by
  intro hw M p x hp m
  dsimp only
  let P := W ∘ x
  let q := outDist p P
  let S := other p P m
  let t := p m / (1-p m)
  let l := fun y => P m y / q y - 1
  let L := lambdaMin W
  have hP : IsChannel P := fun j => hw.1.2.2 (x j)
  have hq := outDist_isPMF hp.1 hP
  have hS : IsPMF S := by
    unfold S
    rw [other_eq_outDist]
    exact outDist_isPMF (otherWeights_isPMF hp m) hP
  have ⟨hL,hL1⟩ := lambdaMin_pos_le_one hw.1 hw.2.2
  have hRatio (y : Y) : L * P m y ≤ q y := by
    unfold q outDist
    calc
      _ = ∑ j, p j * (L * P m y) := by rw [← Finset.sum_mul,hp.1.sum_eq_one,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (lambdaMin_mul_row_le hw.1.2.2 (x j) (x m) y)
          (hp.1.nonneg j)
  have hac : AbsCont (P m) q := by
    intro y hy
    have hh := hRatio y
    rw [hy] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hL) ((hP m).nonneg y)
  have hf : expect (P m) l = InfoTheory.chiSq (P m) q :=
    likelihood_first_chiSq_moment (hP m) hq hac
  have hs : expect (P m) (fun y => (l y)^2) ≤ InfoTheory.chiSq (P m) q / L :=
    likelihood_second_chiSq_moment (hP m) hq hac hL hRatio
  refine ⟨hf,hs,?_⟩
  have hRatioS (y : Y) : L * q y ≤ S y := by
    unfold q S
    rw [other_eq_outDist,outDist_comp_action,outDist_comp_action]
    exact lambdaMin_mul_mixture_le_mixture hw.1.2.2
      ((otherWeights_isPMF hp m).dist x) (hp.1.dist x) y
  have hSdef (y : Y) (hy : 0 < q y) : S y = q y * (1-t*(P m y/q y-1)) := by
    unfold S other t
    change (q y - p m * P m y)/(1-p m) = _
    field_simp [(sub_pos.mpr (hp.2 m).2).ne',hy.ne']
    <;> ring
  have hKL := relativeEntropy_sub_le_ratio_moments (hP m) hq hS hac hL hL1 hRatioS hSdef
  change relEntropyReal (P m) S - relEntropyReal (P m) q ≤
    (t + t^2/(2*L^3))*InfoTheory.chiSq (P m) q
  change relEntropyReal (P m) S - relEntropyReal (P m) q ≤
    t * expect (P m) l + (t^2/(2*L^2))*expect (P m) (fun y => (l y)^2) at hKL
  rw [hf] at hKL
  have ha : 0 ≤ t^2/(2*L^2) := by positivity
  apply hKL.trans
  refine (add_le_add (le_refl (t * InfoTheory.chiSq (P m) q)) (mul_le_mul_of_nonneg_left hs ha)).trans_eq ?_
  field_simp [hL.ne']
  <;> ring

theorem potential_ge_peak_log {p : Fin M → ℝ} (hp : interior p) :
    (1 - θ p) * log (1 / θ p) ≤ potential p := by
  obtain ⟨i,_⟩ := exists_pos_of_isPMF hp.1
  let m := chooseMAP p i
  have hm : p m = peak p := (isLeast_chooseMAP (p := p) i).1
  unfold θ potential
  rw [← hm,sub_sub_cancel]
  refine Finset.single_le_sum (f := fun j => p j * log (1/(1-p j)))
    (fun j _ => mul_nonneg (hp.1.nonneg j) (log_nonneg ?_))
    (Finset.mem_univ m)
  exact (le_div_iff₀ (sub_pos.mpr (hp.2 j).2)).mpr (by linarith [(hp.2 j).1])

private theorem low_posterior_information_gap_le {W : X → Y → ℝ} (hw : mainChannel W)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X)
    {r : ℝ} (hr : 0 < r) (hh : ¬ high r p) :
    gap p (W ∘ x) ≤ penalty W r * change p (W ∘ x) square := by
  let P := W ∘ x
  let q := outDist p P
  let L := lambdaMin W
  have hL := (lambdaMin_pos_le_one hw.1 hw.2.2).1
  have hP : IsChannel P := fun j => hw.1.2.2 (x j)
  have hq := outDist_isPMF hp.1 hP
  have hpm (m : Fin M) : p m ≤ 1-r :=
    (le_csSup (Set.finite_range p).bddAbove ⟨m,rfl⟩).trans (le_of_not_gt hh)
  unfold gap ejsReal
  rw [mutualInfoOf_eq_sum_relEntropy hp.1 hP, ← Finset.sum_sub_distrib,
    square_change_eq_chiSq hw hp, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← mul_sub]
  let t := p m/(1-p m)
  let B := InfoTheory.chiSq (P m) q
  have hB : 0 ≤ B := chiSq_nonneg hq
  have ht : 0 ≤ t := div_nonneg (hp.1.nonneg m) (sub_nonneg.mpr (hp.2 m).2.le)
  have hpmr : r ≤ 1-p m := by linarith [hpm m]
  have ht' : t ≤ p m/r := div_le_div_of_nonneg_left (hp.1.nonneg m) hr hpmr
  have ht2 : t^2 ≤ (p m/r)^2 := pow_le_pow_left₀ ht ht' 2
  have hp2 : p m ^ 3 ≤ p m ^ 2 := by
    convert mul_le_of_le_one_right (sq_nonneg (p m)) (hp.1.le_one m) using 1 <;> ring
  have hcoef : p m * (t+t^2/(2*L^3)) ≤ penalty W r * p m^2 := by
    calc
      _ ≤ p m * (p m/r+(p m/r)^2/(2*L^3)) :=
        mul_le_mul_of_nonneg_left (add_le_add ht'
          (div_le_div_of_nonneg_right ht2 (by positivity))) (hp.1.nonneg m)
      _ = (p m)^2/r + (p m)^3/(2*L^3*r^2) := by
        field_simp [hr.ne', hL.ne']
        <;> ring
      _ ≤ (p m)^2/r + (p m)^2/(2*L^3*r^2) :=
        add_le_add_right (div_le_div_of_nonneg_right hp2 (by positivity)) _
      _ = _ := by
        unfold penalty L
        field_simp [hr.ne', hL.ne']
        <;> ring
  have hmsg := ((oneMessage_proof W) hw M p x hp m).2.2
  change p m * (relEntropyReal (P m) (other p P m) - relEntropyReal (P m) q) ≤ _
  exact (mul_le_mul_of_nonneg_left hmsg (hp.1.nonneg m)).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hB)

theorem oneStepDrifts_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) : oneStepDrifts W := by
  intro hw M p x hp
  dsimp only
  obtain ⟨hpot,hgap⟩ := potential_change_eq_gap W hw hEJS hp x
  exact ⟨potential_eq_entropy_add_odds hp,potential_ge_peak_log hp,hpot,hgap,
    ejs_le_cOne W hw hp x,by
      rw [square_change_eq_chiSq hw hp x]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hP : IsChannel (W ∘ x) := fun _ => hw.1.2.2 _
      rw [chiSq_eq_real_of_positive_weight hp.1 hP (hp.2 i).1,EReal.toReal_coe],
    square_change_nonneg hw hp x,
    fun r hr => ⟨low_posterior_information_gap_le hw hp x hr.1,
      high_posterior_information_le hw.1 hw.2.1 hp.1 x hr⟩⟩

end VLF
