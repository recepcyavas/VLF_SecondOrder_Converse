module

public import VLFProof.EndpointProofs
public import Mathlib.Analysis.Complex.Trigonometric

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

/-- The Rényi loss for one atom of mass one half and a uniform remainder. -/
theorem comparisonExample_proof : comparisonExample := by
  intro M hM i s hs
  dsimp only
  let A : ℝ := (M:ℝ)-1
  let w := width M
  let b := log 2
  let c := 1/(2*A)
  let p : Fin M → ℝ := fun j => if j=i then 1/2 else c
  have hA : 1 ≤ A := by
    have hm : (3:ℝ) ≤ M := by exact_mod_cast hM
    unfold A
    linarith
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hc : 0 < c := by unfold c; positivity
  have hAc : A*c = 1/2 := by unfold c; field_simp [hAp.ne']
  have hch : c ≤ 1/2 := by
    unfold c
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith
  have hsum (f : ℝ → ℝ) : ∑ j, f (p j) = f (1/2)+A*f c := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hrem : ∑ j ∈ Finset.univ.erase i, f (p j) = ∑ _j ∈ Finset.univ.erase i, f c := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [p,(Finset.mem_erase.mp hj).1]
    rw [hrem,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_one]
    simp [p,A,add_comm]
  have hPMF : IsPMF p := by
    refine ⟨fun j => ?_,?_⟩
    · by_cases h : j=i <;> simp [p,h,hc.le]
    · rw [show (∑ j, p j) = (1/2:ℝ)+A*c from hsum id]
      change (1/2:ℝ)+A*c=1
      rw [hAc]
      norm_num
  have hp : peak p = 1/2 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨i,by simp [p]⟩,?_⟩
    rintro x ⟨j,rfl⟩
    by_cases hj : j=i
    · simp [p,hj]
    · simpa only [p,ite_eq_right hj] using hch
  have hb : log (1/2:ℝ) = -b := by unfold b; rw [one_div,log_inv]
  have hd : log c = -(b+w) := by
    unfold c b w width A
    rw [one_div,log_inv,log_mul (by norm_num : (2:ℝ) ≠ 0) hAp.ne']
  have hEntropy : entropy p = b+w/2 := by
    rw [entropy_eq_sum_negMulLog,hsum negMulLog]
    unfold negMulLog
    rw [hb,hd]
    linarith only [show A * (-c * -(b+w)) = (b+w)/2 by
      calc
        _ = (A*c)*(b+w) := by ring
        _ = _ := by rw [hAc]; ring]
  have hGap (t : ℝ) (ht : 0 < t) :
      entropy p - renyi (1+t) p = log (cosh (t*w/2))/t := by
    have hPowHalf : (1/2:ℝ)^(1+t) = (1/2)*exp (-t*b) := by
      rw [rpow_add (by norm_num : 0 < (1/2:ℝ)),rpow_one,rpow_def_of_pos (by norm_num : 0 < (1/2:ℝ)),hb]
      ring
    have hPowRest : c^(1+t) = c*exp (-t*(b+w)) := by
      rw [rpow_add hc,rpow_one,rpow_def_of_pos hc,hd]
      ring
    have hsum' : (∑ j, (p j)^(1+t)) = exp (-t*(b+w/2))*cosh (t*w/2) := by
      rw [hsum (fun x => x^(1+t)),hPowHalf,hPowRest,← mul_assoc,hAc,cosh_eq,← mul_div_assoc,
        mul_add (exp (-t*(b+w/2))),← exp_add,← exp_add]
      rw [show -t*(b+w/2)+t*w/2 = -t*b by ring,show -t*(b+w/2)+ -(t*w/2) = -t*(b+w) by ring]
      ring
    rw [hEntropy,renyi,hsum',log_mul (exp_pos _).ne' (cosh_pos _).ne',log_exp]
    rw [show 1-(1+t) = -t by ring]
    field_simp [ht.ne']
    <;> ring
  change IsPMF p ∧ θ p = 1/2 ∧ entropy p-renyi (1+s) p = _ ∧ entropy p-renyi (orderM M) p = _
  refine ⟨hPMF,by rw [θ,hp]; norm_num,hGap s hs,?_⟩
  have hw : 0 < w := by
    have hm : (3:ℝ) ≤ M := by exact_mod_cast hM
    apply log_pos
    linarith
  have hCosh : log (cosh 1) = kappa := by
    rw [cosh_eq,kappa]
    have he : exp 1+exp (-1) = exp 1*(1+exp (-2)) := by
      rw [mul_add,mul_one,← exp_add]
      norm_num
    rw [he,mul_div_assoc,log_mul (exp_pos _).ne' (by positivity : ((1+exp (-2))/2:ℝ) ≠ 0),log_exp]
  rw [show orderM M = 1+2/w from rfl,hGap (2/w) (div_pos (by norm_num) hw),
    show (2/w)*w/2 = 1 by field_simp [hw.ne'],hCosh]
  change kappa/(2/w) = kappa*w/2
  rw [div_div_eq_mul_div]

end VLF
