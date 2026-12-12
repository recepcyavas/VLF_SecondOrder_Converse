module

public import VLFProof.BECProofs
public import InfoTheoryLib.SourceCoding.Kraft

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF.BEC

private theorem total_closed {s : ℕ} (hs : 0 < s) :
    total s = (s : ℝ)*((k s : ℝ)+2)-(2 : ℝ)^(k s+1) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold total ell
  rw [pow_succ]
  field_simp [hs']
  <;> ring

private theorem two_pow_linear (t : ℕ) :
    t+2 ≤ 2^(t+1) ∧ (0 < t → t+2 < 2^(t+1)) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hp : 2 ≤ 2^(t+1) := by
      rw [pow_succ]
      have ht : 0 < 2^t := by positivity
      omega
    rw [show t.succ+1 = t+1+1 from rfl,pow_succ]
    omega

private theorem binary_kraft_cancel (d : ℕ) :
    (2 : ℝ)^d * (1/2 : ℝ)^d = 1 := by rw [← mul_pow]; norm_num

/-- The affine lower bound in the Kraft weight is tight at depths b and b+1. -/
private theorem depth_lower (b d : ℕ) :
    (b : ℝ)+2 - (2 : ℝ)^(b+1)*(1/2 : ℝ)^d ≤ (d : ℝ) := by
  by_cases h : d ≤ b+1
  · let t := b+1-d
    have hbt : b+1 = d+t := by omega
    have hp : (2 : ℝ)^(b+1)*(1/2 : ℝ)^d = (2 : ℝ)^t := by
      rw [hbt,pow_add,mul_right_comm,binary_kraft_cancel,one_mul]
    have hk : (b : ℝ)+1 = d+(t : ℝ) := by exact_mod_cast hbt
    have ht : (t : ℝ)+1 ≤ (2 : ℝ)^t := by
      cases t with
      | zero => norm_num
      | succ n =>
        exact_mod_cast (two_pow_linear n).1
    linarith only [hp,hk,ht]
  · have hb : b+2 ≤ d := by omega
    have hb' : (b : ℝ)+2 ≤ d := by exact_mod_cast hb
    apply (sub_le_self _ (by positivity)).trans hb'

private theorem prefix_total_lower {s : ℕ} (hs : 0 < s) {c : Fin s → List Bool}
    (hc : IsPrefixCode c) : total s ≤ ∑ i, ((c i).length : ℝ) := by
  have hK : (∑ i, (1/2 : ℝ)^(c i).length) ≤ 1 := by
    simpa only [Fintype.card_bool,Nat.cast_ofNat] using kraft_of_isPrefixCode hc
  rw [total_closed hs]
  calc
    _ ≤ (s : ℝ)*((k s : ℝ)+2)-(2 : ℝ)^(k s+1)*∑ i, (1/2 : ℝ)^(c i).length := by
      have hm := mul_le_mul_of_nonneg_left hK (show 0 ≤ (2 : ℝ)^(k s+1) by positivity)
      linarith only [hm]
    _ = ∑ i, ((k s : ℝ)+2-(2 : ℝ)^(k s+1)*(1/2 : ℝ)^(c i).length) := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      simp [mul_add]
    _ ≤ _ := Finset.sum_le_sum fun i _ => depth_lower (k s) (c i).length

theorem uniformPrefixLength_proof : uniformPrefixLength := by
  intro s hs
  have hpos : 0 < s := hs
  let b := k s
  let a := 2^(b+1)-s
  have hl : 2^b ≤ s := Nat.pow_log_le_self 2 hpos.ne'
  have hu : s < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) s
  have ha : a ≤ s := by
    have hp : 2^(b+1) = 2^b*2 := pow_succ _ _
    omega
  have haEq : a+s = 2^(b+1) := Nat.sub_add_cancel hu.le
  let l : Fin s → ℕ := fun i => if i.val < a then b else b+1
  have hcard : (Finset.univ.filter (fun i : Fin s => i.val < a)).card = a := by
    rw [Fin.card_filter_val_lt,min_eq_right ha]
  have hcard' : (Finset.univ.filter (fun i : Fin s => ¬ i.val < a)).card = s-a := by
    have hb := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (fun i => i.val < a)
    rw [hcard,Finset.card_univ,Fintype.card_fin] at hb
    omega
  have hsum (f : ℕ → ℝ) :
      ∑ i, f (l i) = (a : ℝ)*f b + ((s-a : ℕ) : ℝ)*f (b+1) := by
    simp only [l,apply_ite,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,hcard,hcard']
  have hcast : (a : ℝ)+s = (2 : ℝ)^(b+1) := by exact_mod_cast haEq
  have hK : (∑ i, (1 / Fintype.card Bool : ℝ) ^ l i) ≤ 1 := by
    simp only [Fintype.card_bool,Nat.cast_ofNat]
    rw [hsum (fun n => (1/2 : ℝ)^n),Nat.cast_sub ha,pow_succ (1/2 : ℝ)]
    have hcalc : (a : ℝ)*(1/2 : ℝ)^b + ((s : ℝ)-a)*((1/2 : ℝ)^b*(1/2)) =
        (2 : ℝ)^(b+1)*(1/2 : ℝ)^(b+1) := by
      rw [← hcast,pow_succ (1/2 : ℝ)]
      ring
    rw [hcalc,binary_kraft_cancel]
  obtain ⟨c,hc,hlen⟩ := exists_prefixCode_of_kraft (α := Bool) l hK
  refine ⟨⟨c,hc,?_⟩,?_⟩
  · simp_rw [hlen]
    rw [hsum (fun n => (n : ℝ)),Nat.cast_sub ha,total_closed hpos,← hcast]
    push_cast
    ring
  · rintro _ ⟨c',hc',rfl⟩
    exact prefix_total_lower hpos hc'

theorem pathIncrement_proof : pathIncrement := by
  intro s hs
  dsimp only
  let b := k s
  have hs' : 0 < s := by omega
  have h1 : 2^b ≤ s := Nat.pow_log_le_self 2 hs'.ne'
  have h2 : s < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) s
  have hb : 0 < b := (Nat.le_log_iff_pow_le (by decide) hs'.ne').2 (by simpa using hs)
  have hcs : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hpos : (0 : ℝ) < s := by linarith
  have hd : 0 < (s : ℝ)-1 := by linarith
  have hnext : total (s+1) = ((s : ℝ)+1)*((b : ℝ)+2)-(2 : ℝ)^(b+1) := by
    rw [total_closed (by omega),Nat.cast_add,Nat.cast_one]
    by_cases hh : s+1 < 2^(b+1)
    · rw [show k (s+1) = b from Nat.log_eq_of_pow_le_of_lt_pow (by omega : 2^b ≤ s+1) hh]
    · have heq : s+1 = 2^(b+1) := by omega
      have hk : k (s+1) = b+1 := by rw [heq,k,Nat.log_pow (by decide)]
      have heq' : (s : ℝ)+1 = (2 : ℝ)^(b+1) := by exact_mod_cast heq
      rw [hk,Nat.cast_add,Nat.cast_one,show b+1+1 = (b+1)+1 from rfl,pow_succ,← heq']
      ring
  change total (s+1)/(s : ℝ)-total s/((s : ℝ)-1) = _ ∧ _
  have hstep : total (s+1)/(s : ℝ)-total s/((s : ℝ)-1) =
      ((2 : ℝ)^(b+1)-((b : ℝ)+2))/((s : ℝ)*((s : ℝ)-1)) := by
    rw [hnext,total_closed hs']
    change _ = ((2 : ℝ)^(b+1)-((b : ℝ)+2))/_
    field_simp [hpos.ne',hd.ne']
    <;> ring
  refine ⟨hstep,?_⟩
  rw [hstep]
  apply div_pos _ (mul_pos hpos hd)
  apply sub_pos.mpr
  exact_mod_cast (two_pow_linear b).2 hb

end VLF.BEC
