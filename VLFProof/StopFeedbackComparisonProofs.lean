module

public import VLFProof.BEC
public import Mathlib.Data.Nat.Choose.Sum

/-! Numerical comparison of the published stop-feedback bounds in Section IV-C.
The quantities below are bounds in channel uses. No channel coding conclusion is postulated. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace VLF.BEC

/-- The binomial mass after the k systematic uses, with success probability 1-δ. -/
def receivedMass (k : ℕ) (δ : ℝ) (j : ℕ) :=
  (k.choose j : ℝ)*(1-δ)^j*δ^(k-j)

def receivedCDF (k : ℕ) (δ : ℝ) (i : ℕ) :=
  ∑ j ∈ range (i+1), receivedMass k δ j

/-- Yang and Wesel, ISIT 2024, Theorem 3, (11)-(12). -/
def yangWesel (k : ℕ) (δ : ℝ) :=
  (k:ℝ) + 1/(1-δ) * ∑ i ∈ range k, ((2:ℝ)^k-1)/(2^k-2^i)*receivedCDF k δ i

/-- Devassy et al., ITW 2016, Theorem 9, (23). The term at rank zero is zero. -/
def devassyStopFeedback (k : ℕ) (δ : ℝ) :=
  1/(1-δ) * ((k:ℝ) + ∑ i ∈ range k, ((2:ℝ)^i-1)/(2^k-2^i))

private theorem mass_sum (k : ℕ) (δ : ℝ) :
    ∑ j ∈ range (k+1), receivedMass k δ j = 1 := by
  have h := add_pow (1-δ) δ k
  rw [sub_add_cancel,one_pow] at h
  refine Eq.trans ?_ h.symm
  exact sum_congr rfl fun j _ => by unfold receivedMass; ring

private theorem sum_prefixes (f : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range k, ∑ j ∈ range (i+1), f j =
      ∑ j ∈ range k, ((k:ℝ)-j) * f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,← add_assoc]
    rw [← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun j _ => by push_cast; ring
    · push_cast
      ring

theorem receivedCDF_sum (k : ℕ) (δ : ℝ) :
    ∑ i ∈ range k, receivedCDF k δ i = k*δ := by
  unfold receivedCDF
  rw [sum_prefixes]
  cases k with
  | zero => simp
  | succ k =>
    calc
      _ = ∑ j ∈ range (k+1), ((k+1:ℕ):ℝ)*δ*receivedMass k δ j := by
        refine sum_congr rfl fun j hj => ?_
        have hle : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
        have he : ((k.choose j:ℕ):ℝ)*((k+1:ℕ):ℝ) =
            (((k+1).choose j:ℕ):ℝ)*(((k+1:ℕ):ℝ)-j) := by
          rw [← Nat.cast_sub (show j ≤ k+1 by omega)]
          exact_mod_cast Nat.choose_mul_succ_eq k j
        unfold receivedMass
        rw [show k.succ-j = k-j+1 by omega,pow_succ]
        change (((k+1:ℕ):ℝ)-j) * ((((k+1).choose j:ℕ):ℝ)*(1-δ)^j*(δ^(k-j)*δ)) = _
        linear_combination -((1-δ)^j*δ^(k-j)*δ)*he
      _ = _ := by rw [← mul_sum,mass_sum,mul_one]

private theorem cdf_open {k i : ℕ} (hi : i < k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0:ℝ) 1) :
    receivedCDF k δ i ∈ Set.Ioo (0:ℝ) 1 := by
  have h0 := hδ.1
  have h1 := sub_pos.mpr hδ.2
  have hn (j : ℕ) : 0 ≤ receivedMass k δ j := by unfold receivedMass; positivity
  constructor
  · apply sum_pos' (fun j _ => hn j)
    exact ⟨0,mem_range.mpr (by omega),by simp [receivedMass]; positivity⟩
  · have hle : receivedCDF k δ i ≤ ∑ j ∈ range k, receivedMass k δ j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j _ _ => hn j)
    have he := mass_sum k δ
    rw [sum_range_succ] at he
    have hp : 0 < receivedMass k δ k := by simp [receivedMass]; positivity
    linarith only [he,hp,hle]

/-- The strict comparison at positive erasure for at least two bits. -/
theorem systematic_strict_comparison {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0:ℝ) 1) :
    (k:ℝ)/(1-δ) < yangWesel k δ ∧ yangWesel k δ < devassyStopFeedback k δ := by
  let D := fun i : ℕ => ((2:ℝ)^i-1)/(2^k-2^i)
  let F := receivedCDF k δ
  have hden (i : ℕ) (hi : i < k) : 0 < (2:ℝ)^k-2^i :=
    sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) hi)
  have hn (i : ℕ) (hi : i ∈ range k) : 0 ≤ D i :=
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (hden i (mem_range.mp hi)).le
  have hm : 1 ∈ range k := mem_range.mpr (by omega)
  have hp : 0 < D 1 := div_pos (by norm_num) (hden 1 (by omega))
  have hc := sub_pos.mpr hδ.2
  have hL : 0 < ∑ i ∈ range k, D i*F i :=
    sum_pos' (fun i hi => mul_nonneg (hn i hi) (cdf_open (mem_range.mp hi) hδ).1.le)
      ⟨1,hm,mul_pos hp (cdf_open (mem_range.mp hm) hδ).1⟩
  have hU : ∑ i ∈ range k, D i*F i < ∑ i ∈ range k, D i :=
    sum_lt_sum (fun i hi => mul_le_of_le_one_right (hn i hi) (cdf_open (mem_range.mp hi) hδ).2.le)
      ⟨1,hm,mul_lt_of_lt_one_right hp (cdf_open (mem_range.mp hm) hδ).2⟩
  have he : yangWesel k δ = ((k:ℝ) + ∑ i ∈ range k, D i*F i)/(1-δ) := by
    have hr (i : ℕ) (hi : i ∈ range k) : ((2:ℝ)^k-1)/(2^k-2^i) * F i = F i+D i*F i := by
      have h := hden i (mem_range.mp hi)
      unfold D
      field_simp [h.ne']
      ring
    unfold yangWesel
    rw [sum_congr rfl hr,sum_add_distrib,receivedCDF_sum]
    field_simp [hc.ne']
    ring
  rw [he,devassyStopFeedback,one_div,inv_mul_eq_div]
  exact ⟨(div_lt_div_iff_of_pos_right hc).mpr (lt_add_of_pos_right _ hL),
    (div_lt_div_iff_of_pos_right hc).mpr (add_lt_add_right hU _)⟩

end VLF.BEC
