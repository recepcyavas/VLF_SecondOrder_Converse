module

public import VLFProof.RenyiProofs

public noncomputable section

open InfoTheory Real
open scoped Classical
namespace VLF

private def omegaWeight (t : ℝ) : ℝ := 1 - t + exp (-2) * t

private theorem omegaWeight_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < omegaWeight t := by
  unfold omegaWeight
  have h := exp_pos (-2 : ℝ)
  rcases eq_or_lt_of_le ht.1 with ht₀ | ht₀
  · rw [← ht₀]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h ht₀)

private theorem psi_zero : psi 0 = 0 := by simp [psi]
private theorem psi_one : psi 1 = 1 := by simp [psi]

private theorem gap_half : 2 * ((1:ℝ)/2 - psi (1/2)) = kappa := by
  unfold psi kappa
  rw [show (1:ℝ) - 1 / 2 + exp (-2) * (1 / 2) = (1 + exp (-2)) / 2 by ring]
  ring

private theorem gap_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => t - psi t) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (omegaWeight_pos x hx)
    (omegaWeight_pos y hy) ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  rw [show a * omegaWeight x + b * omegaWeight y = omegaWeight (a*x + b*y) by
    unfold omegaWeight; nlinarith only [hab]] at hlog
  change a * (x - psi x) + b * (y - psi y) ≤ a*x+b*y - psi (a*x+b*y)
  unfold psi
  change a * (x - (-(1 : ℝ) / 2 * log (omegaWeight x))) +
      b * (y - (-(1 : ℝ) / 2 * log (omegaWeight y))) ≤
      a*x+b*y - (-(1 : ℝ) / 2 * log (omegaWeight (a*x+b*y)))
  linarith only [hlog]

theorem kappa_pos : 0 < kappa := by
  have h := exp_pos (1 : ℝ)
  have he := exp_pos (-1 : ℝ)
  have hne : exp (1 : ℝ) ≠ exp (-1 : ℝ) := (exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)).ne'
  have hprod : exp (1 : ℝ) * exp (-1 : ℝ) = 1 := by rw [← exp_add]; norm_num
  have hsum : 2 < exp (1 : ℝ) + exp (-1 : ℝ) := by
    have hgt := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith only [hgt,hprod,h,he, sq_nonneg (exp (1 : ℝ) + exp (-1 : ℝ) - 2)]
  have halg : exp (1 : ℝ) * ((1 + exp (-2)) / 2) =
      (exp (1 : ℝ) + exp (-1 : ℝ)) / 2 := by
    rw [← mul_div_assoc,mul_add,mul_one,← exp_add,show (1:ℝ) + -2 = -1 by norm_num]
  have hl := log_pos (show 1 < (exp (1 : ℝ) + exp (-1 : ℝ))/2 by linarith)
  rw [← halg, log_mul h.ne' (by positivity : (1 + exp (-2 : ℝ))/2 ≠ 0), log_exp] at hl
  exact hl

theorem endpoint_gap (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    kappa * t * (1-t) ≤ kappa * min t (1-t) ∧ kappa * min t (1-t) ≤ t - psi t := by
  have hp : t*(1-t) ≤ min t (1-t) := le_min
    (mul_le_of_le_one_right ht.1 (by linarith [ht.1]))
    (mul_le_of_le_one_left (by linarith [ht.2]) ht.2)
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hp kappa_pos.le], ?_⟩
  have hhalf : (1 : ℝ) / 2 ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  by_cases hlo : t ≤ 1/2
  · have h := gap_concave.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from by norm_num) hhalf
      (show 0 ≤ 1-2*t by linarith) (show 0 ≤ 2*t by linarith [ht.1])
      (show (1-2*t)+2*t = 1 by ring)
    simp only [smul_eq_mul,psi_zero,sub_zero,mul_zero,zero_add] at h
    rw [show 2*t*(1/2) = t by ring] at h
    rw [min_eq_left (by linarith)]
    nlinarith only [h, congrArg (· * t) gap_half]
  · have h := gap_concave.2 hhalf (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from by norm_num)
      (show 0 ≤ 2*(1-t) by linarith [ht.2]) (show 0 ≤ 2*t-1 by linarith)
      (show 2*(1-t)+(2*t-1) = 1 by ring)
    simp only [smul_eq_mul,psi_one,sub_self,mul_zero,add_zero] at h
    rw [show 2*(1-t)*(1/2)+(2*t-1)*1 = t by ring] at h
    rw [min_eq_right (by linarith)]
    nlinarith only [h, congrArg (· * (1-t)) gap_half]


theorem weighted_log_inverse_le (t : ℝ) (ht : 0 ≤ t) :
    t * log (1/t) ≤ exp (-1) := by
  rcases eq_or_lt_of_le ht with hz | hp
  · simp [← hz,(exp_pos (-1 : ℝ)).le]
  let a := exp (-1 : ℝ)
  have ha : 0 < a := exp_pos _
  have h := log_le_sub_one_of_pos (div_pos ha hp)
  rw [log_div ha.ne' hp.ne',show log a = -1 from log_exp _] at h
  have h' := mul_le_mul_of_nonneg_right h hp.le
  simp only [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h'
  rw [log_div (by norm_num) hp.ne',log_one,zero_sub]
  linarith only [h']

private theorem width_pos {M : ℕ} (hM : 3 ≤ M) : 0 < width M := by
  unfold width
  apply log_pos
  have h : (3 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

theorem renyi_extremal_power {M : ℕ} (hM : 3 ≤ M) {p : Fin M → ℝ} (hp : IsPMF p)
    (m : Fin M) :
    (p m)^(orderM M) + exp (-2) * (1-p m)^(orderM M) ≤ ∑ j, (p j)^(orderM M) := by
  let S := Finset.univ.erase m
  let k := S.card
  have hk : (k : ℝ) = (M : ℝ) - 1 := by
    unfold k S
    rw [Finset.card_erase_of_mem (Finset.mem_univ m),Finset.card_univ,Fintype.card_fin]
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ M by omega))
  have hk₀ : (0 : ℝ) < k := by
    have h : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  let α := orderM M
  have hα : 1 ≤ α := by unfold α orderM; linarith [div_pos (by norm_num : (0:ℝ) < 2) (width_pos hM)]
  have hs : ∑ j ∈ S, p j = 1 - p m := by
    have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) p (Finset.mem_univ m)
    rw [hp.sum_eq_one] at hh
    linarith
  have hweights : ∑ _j ∈ S, (1 : ℝ)/k = 1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    change (k : ℝ) * (1 / k) = 1
    field_simp
  have hJ := (convexOn_rpow hα).map_sum_le (t := S) (p := p)
    (w := fun _ => (1 : ℝ)/k) (fun _ _ => by positivity) hweights (fun j _ => hp.nonneg j)
  simp only [smul_eq_mul,← Finset.mul_sum,hs] at hJ
  have hJ' : (k : ℝ) * ((1/(k:ℝ)) * (1-p m))^α ≤ ∑ j ∈ S, (p j)^α := by
    have h := mul_le_mul_of_nonneg_left hJ hk₀.le
    rw [← mul_assoc, mul_one_div_cancel hk₀.ne',one_mul] at h
    exact h
  have hcoef : ((k : ℝ)^(1-α)) = exp (-2) := by
    rw [rpow_def_of_pos hk₀]
    congr 1
    rw [hk]
    change log ((M : ℝ)-1) * (1 - (1 + 2 / width M)) = -2
    change width M * (1 - (1 + 2 / width M)) = -2
    field_simp [(width_pos hM).ne']
    <;> ring
  have hkc : (k : ℝ) * ((k : ℝ)⁻¹)^α = exp (-2) := by
    rw [← rpow_neg_eq_inv_rpow]
    calc
      _ = ((k : ℝ)^ (1 : ℝ)) * (k : ℝ)^(-α) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add hk₀,← sub_eq_add_neg,hcoef]
  rw [mul_rpow (by positivity) (sub_nonneg.mpr (hp.le_one m)),one_div,← mul_assoc,hkc] at hJ'
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  exact (add_le_add_right hJ' _).trans_eq (by ring)


private theorem terminal_power_log_bound (t s : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hs : 0 < s) :
    log ((1-t)^(1+s) + exp (-2)*t^(1+s)) ≥ log (omegaWeight t) - s*cZero := by
  let ω := omegaWeight t
  let a := (1-t)/ω
  let b := exp (-2)*t/ω
  have hω : 0 < ω := omegaWeight_pos t ⟨ht.le,ht'.le⟩
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht'.le) hω.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg (exp_pos _).le ht.le) hω.le
  have hsum : a+b = 1 := by
    unfold a b ω
    rw [← add_div]
    exact div_self hω.ne'
  have hωlow : exp (-2) ≤ ω := by
    have h : exp (-2 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    unfold ω omegaWeight
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ht'.le)]
  have hωb : exp (-2)*t ≤ ω := le_add_of_nonneg_left (sub_nonneg.mpr ht'.le)
  have hat : a ≤ exp 2 * (1-t) := by
    apply (div_le_iff₀ hω).mpr
    have hh := mul_le_mul_of_nonneg_left hωlow (mul_nonneg (exp_pos (2:ℝ)).le (sub_nonneg.mpr ht'.le))
    have hprod : exp (2:ℝ) * exp (-2:ℝ) = 1 := by rw [← exp_add]; norm_num
    nlinarith only [hh, congrArg (fun x => x*(1-t)) hprod]
  have hbt : b ≤ t := by
    apply (div_le_iff₀ hω).mpr
    simpa only [mul_comm ω t] using mul_le_mul_of_nonneg_right hωlow ht.le
  have hl0 : 0 ≤ log (1/(1-t)) :=
    log_nonneg ((le_div_iff₀ (sub_pos.mpr ht')).mpr (by linarith))
  have hl1 : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ ht).mpr (by simpa using ht'.le))
  have hza : a * log (1/(1-t)) ≤ exp 1 := by
    have hh := mul_le_mul_of_nonneg_right hat hl0
    have hh' := mul_le_mul_of_nonneg_left
      (weighted_log_inverse_le (1-t) (sub_nonneg.mpr ht'.le)) (exp_pos (2 : ℝ)).le
    have hprod : exp (2:ℝ) * exp (-1:ℝ) = exp 1 := by
      rw [← exp_add]
      norm_num
    nlinarith only [hh,hh',hprod]
  have hzb : b * log (1/t) ≤ exp (-1) :=
    (mul_le_mul_of_nonneg_right hbt hl1).trans (weighted_log_inverse_le t ht.le)
  have hp : 0 < (1-t)^s := rpow_pos_of_pos (sub_pos.mpr ht') _
  have hq : 0 < t^s := rpow_pos_of_pos ht _
  have hj := strictConcaveOn_log_Ioi.concaveOn.2 hp hq ha hb hsum
  simp only [smul_eq_mul,log_rpow (sub_pos.mpr ht'),log_rpow ht] at hj
  have hlogs : log (1/(1-t)) = -log (1-t) := by rw [one_div,log_inv]
  have hlogt : log (1/t) = -log t := by rw [one_div,log_inv]
  rw [hlogs] at hza
  rw [hlogt] at hzb
  have hj' : -s*cZero ≤ log (a*(1-t)^s + b*t^s) := by
    unfold cZero
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hza _ |>.trans
      (add_le_add_left hzb _)) hs.le
    nlinarith only [hh,hj]
  have hmix : 0 < a*(1-t)^s + b*t^s :=
    add_pos_of_pos_of_nonneg (mul_pos (div_pos (sub_pos.mpr ht') hω) hp)
      (mul_nonneg hb hq.le)
  have hfactor : (1-t)^(1+s) + exp (-2)*t^(1+s) =
      ω*(a*(1-t)^s+b*t^s) := by
    rw [rpow_add (sub_pos.mpr ht'),rpow_add ht,rpow_one,rpow_one]
    unfold a b
    field_simp
  rw [hfactor,log_mul hω.ne' hmix.ne']
  linarith

theorem renyi_le_width_psi {M : ℕ} (hM : 3 ≤ M) {p : Fin M → ℝ} (hp : IsPMF p) :
    renyi (orderM M) p ≤ width M * psi (θ p) + cZero := by
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ p
    (show (Finset.univ : Finset (Fin M)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
  have hpeak : peak p = p m := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨m,rfl⟩,?_⟩
    rintro x ⟨j,rfl⟩
    exact hm j (Finset.mem_univ _)
  have hpm : 0 < p m := by
    obtain ⟨j,hj⟩ := exists_pos_of_isPMF hp
    exact hj.trans_le (hm j (Finset.mem_univ _))
  let t := 1-p m
  have ht : 0 ≤ t := sub_nonneg.mpr (hp.le_one _)
  have ht' : t < 1 := by dsimp [t]; linarith
  have hθ : θ p = t := by unfold θ t; rw [hpeak]
  let D := width M
  let s := 2/D
  have hD : 0 < D := width_pos hM
  have hs : 0 < s := div_pos (by norm_num) hD
  have hJ := renyi_extremal_power hM hp m
  have hJ' : (1-t)^(1+s) + exp (-2)*t^(1+s) ≤ ∑ j, (p j)^(1+s) := by
    have hp' : 1-t = p m := by unfold t; ring
    rw [hp']
    exact hJ
  have hα : 1+s = orderM M := rfl
  rw [hθ,← hα]
  unfold renyi
  rw [show 1 - (1+s) = -s by ring]
  apply (div_le_iff_of_neg (by linarith : -s < 0)).mpr
  rcases eq_or_lt_of_le ht with hz | ht₀
  · have hh : (1 : ℝ) ≤ ∑ j, (p j)^(1+s) := by simpa [← hz,zero_rpow (by linarith : 1+s ≠ 0)] using hJ'
    have hh' := log_nonneg hh
    have hc : 0 ≤ cZero := by unfold cZero; positivity
    rw [← hz,psi_zero,mul_zero,zero_add]
    exact (mul_nonpos_of_nonneg_of_nonpos hc (by linarith)).trans hh'
  · have hl : 0 < (1-t)^(1+s) + exp (-2)*t^(1+s) := by
      exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos (sub_pos.mpr ht') _)
        (mul_nonneg (exp_pos _).le (rpow_nonneg ht _))
    have hh := (terminal_power_log_bound t s ht₀ ht' hs).trans (log_le_log hl hJ')
    change (D*psi t+cZero)*(-s) ≤ _
    have hmul : D*s = 2 := by unfold s; field_simp
    have hfactor : (D * psi t + cZero) * (-s) = log (omegaWeight t)-s*cZero := by
      unfold psi
      change (D * (-(1:ℝ)/2*log (omegaWeight t)) + cZero) * (-s) = _
      nlinarith only [congrArg (fun x => x*log (omegaWeight t)) hmul]
    rwa [hfactor]

theorem endpointPenalty_proof : endpointPenalty :=
  ⟨kappa_pos,endpoint_gap,fun _ hM _ hp => renyi_le_width_psi hM hp⟩

theorem pointwiseRenyi_proof : pointwiseRenyi := by
  intro M hM p hp
  have htheta : θ p ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ p
      (show (Finset.univ : Finset (Fin M)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩)
    have hpeak : peak p = p m := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨m,rfl⟩,?_⟩
      rintro x ⟨j,rfl⟩
      exact hm j (Finset.mem_univ _)
    unfold θ
    rw [hpeak]
    exact ⟨sub_nonneg.mpr (hp.le_one _),sub_le_self _ (hp.nonneg _)⟩
  have hgap := (endpoint_gap _ htheta).1.trans (endpoint_gap _ htheta).2
  have hh := mul_le_mul_of_nonneg_left hgap (width_pos hM).le
  have hi := renyi_le_width_psi hM hp
  nlinarith only [hh,hi]

end VLF
