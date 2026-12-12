module

public import VLFProof.BECProofs
public import VLFProof.FanoProofs

public noncomputable section
open InfoTheory InfoTheory.CoverThomas Real Filter Asymptotics
open scoped Classical Topology
namespace VLF.BEC

private theorem prefix_nats_approx {M : ℕ} (hM : 2 ≤ M) :
    |ell M*log 2-log M| ≤ 2*log 2 := by
  have hm : 0 < M := by omega
  have hm' : (0:ℝ) < M := by exact_mod_cast hm
  have hp := Nat.pow_log_le_self 2 hm.ne'
  have hq := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hp' : (2:ℝ)^k M ≤ M := by exact_mod_cast hp
  have hq' : (M:ℝ) < (2:ℝ)^(k M+1) := by exact_mod_cast hq
  have hlo := log_le_log (show 0 < (2:ℝ)^k M by positivity) hp'
  have hhi := log_le_log hm' hq'.le
  rw [log_pow] at hlo hhi
  push_cast at hhi
  let z := 1-(2:ℝ)^k M/M
  have hz₀ : 0 ≤ z := sub_nonneg.mpr ((div_le_one₀ hm').mpr hp')
  have hz₁ : z ≤ 1 := sub_le_self _ (by positivity)
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  apply abs_le.mpr
  change -(2*log 2) ≤ ((k M:ℝ)+2*z)*log 2-log M ∧
    ((k M:ℝ)+2*z)*log 2-log M ≤ 2*log 2
  constructor
  · nlinarith only [hhi,hlog,mul_nonneg hz₀ hlog]
  · nlinarith only [hlo,mul_le_mul_of_nonneg_right hz₁ hlog]

private theorem optimum_capacity_approx {M : ℕ} (hM : 2 ≤ M)
    {δ e : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ))) :
    |capacity (bec δ)*optimum M δ e-(1-e)*log M| ≤ 1+2*log 2 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hm1 : 0 < (M:ℝ)-1 := by
    have h : (2:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hr : transmit M e = (1-e)-e/((M:ℝ)-1) := by
    unfold transmit
    field_simp [hm1.ne']
    ring
  have he1 : e ≤ 1 := he.2.trans (sub_le_self _ (by positivity))
  have hq₀ : 0 ≤ transmit M e := by
    unfold transmit
    apply div_nonneg _ hm1.le
    have h := (div_le_iff₀ hm).mp (show 1/(M:ℝ) ≤ 1-e by linarith only [he.2])
    linarith only [h,mul_comm (1-e) (M:ℝ)]
  have hq₁ : transmit M e ≤ 1 := by
    rw [hr]
    have hh : 0 ≤ e/((M:ℝ)-1) := div_nonneg he.1 hm1.le
    linarith only [he.1,hh]
  have hLog : 0 ≤ log (M:ℝ) := log_nonneg (by linarith only [hm1])
  have hSmall : |e/((M:ℝ)-1)*log M| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg he.1 hm1.le) hLog),div_mul_eq_mul_div,div_le_one₀ hm1]
    exact (mul_le_of_le_one_left hLog he1).trans (log_le_sub_one_of_pos hm)
  have hcap := (capacity_bec hδ.1 hδ.2.le).1
  have hX : capacity (bec δ)*optimum M δ e = transmit M e*ell M*log 2 := by
    rw [hcap,optimum]
    field_simp [(sub_pos.mpr hδ.2).ne']
    <;> ring
  have heq : capacity (bec δ)*optimum M δ e-(1-e)*log M =
      transmit M e*(ell M*log 2-log M)-e/((M:ℝ)-1)*log M := by
    rw [hX,hr]
    ring
  rw [heq]
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero,zero_sub,abs_neg]
  rw [abs_mul,abs_of_nonneg hq₀]
  have h1 := (mul_le_of_le_one_left (abs_nonneg (ell M*log 2-log M)) hq₁).trans (prefix_nats_approx hM)
  linarith only [h1,hSmall]

theorem fixedErrorExpansion_of_minimumLength (hMin : minimumLength) : fixedErrorExpansion := by
  intro δ hδ e he
  let W := bec δ
  let C := capacity W
  let A := 1-e
  let K := 1+2*log 2
  have hw : dmc W := ⟨inferInstance,inferInstance,bec_isChannel hδ.1 hδ.2.le⟩
  have hc : 0 < C := by
    unfold C W
    rw [(capacity_bec hδ.1 hδ.2.le).1]
    exact mul_pos (sub_pos.mpr hδ.2) (log_pos (by norm_num))
  have hA : 0 < A := sub_pos.mpr he.2
  have hA1 : A ≤ 1 := sub_le_self _ he.1
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (max (2:ℝ) (1/A))
  have hm₂ : 2 ≤ m₀ := by
    have h := (le_max_left (2:ℝ) (1/A)).trans hm₀.le
    exact_mod_cast h
  have hm₀p : (0:ℝ) < m₀ := by exact_mod_cast (show 0 < m₀ by omega)
  have hBound₀ : e ≤ 1-1/(m₀:ℝ) := by
    have hb := (div_lt_iff₀ hA).mp ((le_max_right (2:ℝ) (1/A)).trans_lt hm₀)
    have hh := (div_lt_iff₀ hm₀p).mpr (show 1 < A*(m₀:ℝ) by simpa only [mul_comm] using hb)
    change (1:ℝ)/(m₀:ℝ) < 1-e at hh
    linarith only [hh]
  have hfeasible (m : ℕ) (hm : 2 ≤ m) (hE : e ≤ 1-1/(m:ℝ)) :
      ∃ d : Code Bool Erased m, regular W d ∧ error W d ≤ e ∧ mean W d = optimum m δ e :=
    ((hMin m hm δ hδ e).1 ⟨he.1,hE⟩).1
  obtain ⟨d₀,hreg₀,hErr₀,hTime₀⟩ := hfeasible m₀ hm₂ hBound₀
  apply IsBigO.of_bound ((K+log 2)/A)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (optimum m₀ δ e)] with N hN hN₀
  let m := mStar W N e
  have hm₀a : m₀ ∈ sizes W N e := ⟨d₀,hN,⟨he.1,he.2.le⟩,hreg₀,hTime₀.le.trans hN₀,hErr₀⟩
  have hGreat : IsGreatest (sizes W N e) m := operationalMaximum_proof W hw N e hN he
  have hm₀m : m₀ ≤ m := hGreat.2 hm₀a
  have hmm : 2 ≤ m := hm₂.trans hm₀m
  have hm_next : 2 ≤ m+1 := by omega
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmono (s : ℕ) (hs : m₀ ≤ s) : e ≤ 1-1/(s:ℝ) := by
    have hms : (m₀:ℝ) ≤ s := by exact_mod_cast hs
    exact hBound₀.trans (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hm₀p hms) 1)
  have hE := hmono m hm₀m
  have hE' := hmono (m+1) (by omega)
  obtain ⟨d,hd⟩ := hGreat.1
  have hOpt : optimum m δ e ≤ N :=
    (((hMin m hmm δ hδ e).1 ⟨he.1,hE⟩).2
      (show mean W d ∈ lengths m δ e from ⟨d,hd.2.2.1,hd.2.2.2.2,rfl⟩)).trans hd.2.2.2.1
  have hNext : N < optimum (m+1) δ e := by
    by_contra hNot
    obtain ⟨d',hd',he',ht'⟩ := hfeasible (m+1) hm_next hE'
    have hf : m+1 ∈ sizes W N e := ⟨d',hN,⟨he.1,he.2.le⟩,hd',ht'.le.trans (le_of_not_gt hNot),he'⟩
    have hb := hGreat.2 hf
    omega
  have hLogSucc : log (↑(m+1) : ℝ) ≤ log (m:ℝ)+log 2 := by
    rw [← log_mul hm.ne' (by norm_num : (2:ℝ) ≠ 0)]
    apply log_le_log (by positivity)
    push_cast
    have h' : (2:ℝ) ≤ m := by exact_mod_cast hmm
    linarith
  have hlo := (abs_le.mp (optimum_capacity_approx hmm hδ (show e ∈ Set.Icc (0:ℝ) _ from ⟨he.1,hE⟩))).1
  have hhi := (abs_le.mp (optimum_capacity_approx hm_next hδ (show e ∈ Set.Icc (0:ℝ) _ from ⟨he.1,hE'⟩))).2
  change ‖log (m:ℝ)-N*C/A‖ ≤ (K+log 2)/A*‖(1:ℝ)‖
  rw [norm_one,mul_one,Real.norm_eq_abs]
  apply abs_le.mpr
  have hEq : (log (m:ℝ)-N*C/A)*A = A*log (m:ℝ)-C*N := by
    field_simp [hA.ne'] <;> ring
  have hUpper : A*log (m:ℝ)-C*N ≤ K := by
    have hh := mul_le_mul_of_nonneg_left hOpt hc.le
    linarith only [hlo,hh]
  have hLower : -(K+log 2) ≤ A*log (m:ℝ)-C*N := by
    have hh := mul_le_mul_of_nonneg_left hNext.le hc.le
    have hl := mul_le_mul_of_nonneg_left hLogSucc hA.le
    have hq := mul_le_of_le_one_left (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hA1
    linarith only [hhi,hh,hl,hq]
  constructor
  · rw [← neg_div]
    exact (div_le_iff₀ hA).mpr (hEq.symm ▸ hLower)
  · apply (le_div_iff₀ hA).mpr
    rw [hEq]
    exact hUpper.trans (le_add_of_nonneg_right (log_nonneg (by norm_num)))

end VLF.BEC
