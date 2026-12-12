module

public import VLFProof.RegimeExpansionProofs
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Polyanskiy, Poor and Verdú (IEEE TIT, 2011), Theorem 6, p. 4910,
(98)–(100). This file optimizes the published numerical expression. It does
not assume or reprove a coding theorem. We work in nats throughout. -/
@[expose] public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology Classical
namespace VLF.PPV

/-- Equation (99). -/
def fanoTerm (M : ℕ) (x : ℝ) := x * log ((M:ℝ)-1) + binEntropy x

/-- The expression inside the supremum in (98), including the minimum
and the positive part. The parameter l denotes the ratio in (100). -/
def atThreshold (C D l e : ℝ) (M : ℕ) (x : ℝ) :=
  (log M - fanoTerm M x - min (fanoTerm M e) (e/x * log M)) / C +
    max ((1-e)/D * log (l*x / (e*(1-x))) - binEntropy e/D) 0

def thresholds (M : ℕ) := Set.Ioc (0:ℝ) (1 - 1/(M:ℝ))

def delayBound (C D l e : ℝ) (M : ℕ) :=
  sSup (atThreshold C D l e M '' thresholds M)

/-- The permitted message sizes are those that pass the numerical
test. Membership makes no claim about existence of a code. -/
def permitted (C D l e N : ℝ) :=
  {M : ℕ | 2 ≤ M ∧ e ∈ thresholds M ∧ delayBound C D l e M ≤ N}

def logUpper (C D l e N : ℝ) := log ((sSup (permitted C D l e N) : ℕ) : ℝ)

variable {C D l e x : ℝ} {M : ℕ}

private theorem threshold_lt_one (hM : 2 ≤ M) (hx : x ∈ thresholds M) : x < 1 := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  exact hx.2.trans_lt (sub_lt_self _ (by positivity))

/-- The admissible interval controls the log odds even as its right
endpoint tends to one. Both inequalities use the same endpoint. -/
theorem fano_bounds (hM : 2 ≤ M) (hx : x ∈ thresholds M) :
    x * log M ≤ fanoTerm M x ∧ log (x/(1-x)) ≤ fanoTerm M x := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm₀ : (0:ℝ) < M := by linarith
  have hm₁ : (0:ℝ) < M-1 := by linarith
  have hx₀ := hx.1
  have hx₁ := threshold_lt_one hM hx
  have hden := sub_pos.mpr hx₁
  have hxm : x*(M:ℝ) ≤ M-1 := by
    have h := mul_le_mul_of_nonneg_right hx.2 hm₀.le
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hm₀.ne'] at h
    exact h
  have hlt : log x ≤ log ((M:ℝ)-1) - log M := by
    rw [← log_div hm₁.ne' hm₀.ne']
    exact log_le_log hx₀ ((le_div_iff₀ hm₀).mpr hxm)
  have hlog : log x - log (1-x) ≤ log ((M:ℝ)-1) := by
    rw [← log_div hx₀.ne' hden.ne']
    exact log_le_log (div_pos hx₀ hden) ((div_le_iff₀ hden).mpr (by linarith only [hxm]))
  unfold fanoTerm binEntropy
  rw [log_inv,log_inv,log_div hx₀.ne' hden.ne']
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hlt hx₀.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hden.le
      (log_nonpos hden.le (sub_le_self _ hx₀.le))
    linarith only [h₁,h₂]
  · have h₁ := mul_le_mul_of_nonneg_left hlog hx₀.le
    linarith only [h₁,log_nonpos hx₀.le hx₁.le]

/-- A uniform upper estimate for every admissible threshold, including
thresholds depending on M. -/
theorem threshold_upper (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    (hM : 2 ≤ M) (he : e ∈ thresholds M) (hx : x ∈ thresholds M) :
    C * atThreshold C D l e M x ≤ (1-e) * (log M + log (1/e)) := by
  have hd := hc.trans_le hD
  have he₁ := threshold_lt_one hM he
  have hx₁ := threshold_lt_one hM hx
  have he₀ := he.1
  have hx₀ := hx.1
  have hX := sub_pos.mpr hx₁
  have hE := sub_pos.mpr he₁
  have hlog : 0 ≤ log (M:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
  have hF := fano_bounds hM hx
  have hF₀ := (mul_nonneg hx₀.le hlog).trans hF.1
  have hmin : e * log M ≤ min (fanoTerm M e) (e/x * log M) := by
    apply le_min (fano_bounds hM he).1
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hx₀).mpr
      (mul_le_of_le_one_right he₀.le hx₁.le)) hlog
  have hlog₀ : 0 ≤ log (1/e) := log_nonneg ((le_div_iff₀ he₀).mpr (by simpa using he₁.le))
  have hratio : log (l*x/(e*(1-x))) ≤ fanoTerm M x + log (1/e) := by
    rw [log_div (mul_pos hl.1 hx₀).ne' (mul_pos he₀ hX).ne',
      log_mul hl.1.ne' hx₀.ne', log_mul he₀.ne' hX.ne',one_div,log_inv]
    have h := hF.2
    rw [log_div hx₀.ne' hX.ne'] at h
    linarith only [h,log_nonpos hl.1.le hl.2]
  let T := fanoTerm M x + log (1/e)
  have ht : 0 ≤ T := add_nonneg hF₀ hlog₀
  have hconf : max ((1-e)/D * log (l*x/(e*(1-x))) - binEntropy e/D) 0 ≤
      (1-e)/C * T := by
    have hb := div_nonneg (binEntropy_nonneg he₀.le he₁.le) hd.le
    refine max_le ?_ (mul_nonneg (div_nonneg hE.le hc.le) ht)
    exact (sub_le_self _ hb).trans ((mul_le_mul_of_nonneg_left hratio
      (div_nonneg hE.le hd.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hE.le hc hD) ht))
  have h := mul_le_mul_of_nonneg_left hconf hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h
  unfold atThreshold
  rw [mul_add,mul_div_cancel₀ _ hc.ne']
  unfold T at h
  linarith only [h,hmin,mul_nonneg he₀.le hF₀]

/-- At x ↓ 0 the Fano term at x vanishes. We only use the upper
bound F_M(e) for the minimum here. -/
theorem threshold_sandwich (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    (hM : 2 ≤ M) (he : e ∈ thresholds M) :
    IsLUB (atThreshold C D l e M '' thresholds M) (delayBound C D l e M) ∧
    (1-e) * log M - binEntropy e < C * delayBound C D l e M ∧
    C * delayBound C D l e M ≤ (1-e) * (log M + log (1/e)) := by
  let S := atThreshold C D l e M '' thresholds M
  have hne : S.Nonempty := ⟨_,e,he,rfl⟩
  have hub : (1-e) * (log M + log (1/e)) / C ∈ upperBounds S := by
    rintro _ ⟨x,hx,rfl⟩
    apply (le_div_iff₀ hc).mpr
    rw [mul_comm]
    exact threshold_upper hc hD hl hM he hx
  have hg : IsLUB S (delayBound C D l e M) := isLUB_csSup hne ⟨_,hub⟩
  refine ⟨hg,?_,by simpa only [mul_comm C] using (le_div_iff₀ hc).mp (hg.2 hub)⟩
  have hF : fanoTerm M e < e*log M + binEntropy e := by
    have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
    exact add_lt_add_left (mul_lt_mul_of_pos_left
      (log_lt_log (by linarith : 0 < (M:ℝ)-1) (sub_lt_self _ zero_lt_one)) he.1) _
  have hlim : Tendsto (fun x => log M - fanoTerm M x - fanoTerm M e)
      (𝓝[>] (0:ℝ)) (𝓝 (log M - fanoTerm M e)) := by
    have h : Continuous (fun x => log M - fanoTerm M x - fanoTerm M e) := by
      unfold fanoTerm
      fun_prop
    simpa only [fanoTerm,zero_mul,binEntropy_zero,add_zero,sub_zero] using
      h.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hsmall : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ thresholds M := by
    have h := he.1.trans_le he.2
    exact Ioc_mem_nhdsGT h
  have hle : log M - fanoTerm M e ≤ C * delayBound C D l e M := by
    apply le_of_tendsto hlim
    filter_upwards [hsmall] with x hx
    have h := mul_le_mul_of_nonneg_left (show atThreshold C D l e M x ≤
        delayBound C D l e M from hg.1 ⟨x,hx,rfl⟩) hc.le
    unfold atThreshold at h
    rw [mul_add,mul_div_cancel₀ _ hc.ne'] at h
    refine le_trans ?_ h
    refine (sub_le_sub_left (min_le_left _ (e/x * log M)) _).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg hc.le (le_max_right _ _))
  linarith only [hF,hle]

theorem finite_upper (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    {N : ℝ} (h : M ∈ permitted C D l e N) :
    log M < (C*N + binEntropy e) / (1-e) := by
  obtain ⟨hM,he,hN⟩ := h
  have h₁ := (threshold_sandwich hc hD hl hM he).2.1
  have h₂ := mul_le_mul_of_nonneg_left hN hc.le
  exact (lt_div_iff₀ (sub_pos.mpr (threshold_lt_one hM he))).mpr (by linarith only [h₁,h₂])

/-- The optimization over message counts is finite, with no regularity
assumption in the message parameter of the threshold supremum. -/
theorem permitted_finite (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    (e N : ℝ) : (permitted C D l e N).Finite := by
  apply (Set.finite_Iic (a := Nat.floor (exp ((C*N + binEntropy e)/(1-e))))).subset
  intro m hm
  have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm.1
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  apply (Nat.le_floor_iff' hmpos.ne').mpr
  have hh := exp_le_exp.mpr (finite_upper hc hD hl hm).le
  rwa [exp_log hm'] at hh

/-- Rounding down e times exp(NC/(1-e)) gives a message count that
passes every threshold test. This is a numerical witness only. -/
private theorem witness (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    (he : e ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℝ in atTop, ∃ M ∈ permitted C D l e N,
      N*C/(1-e) - log (1/e) - log 2 ≤ log M := by
  let t := fun N : ℝ => N*C/(1-e) - log (1/e)
  have hE := sub_pos.mpr he.2
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop ((b + log (1/e))*(1-e)/C)] with N hn
    exact le_sub_iff_add_le.mpr ((le_div_iff₀ hE).mpr ((div_le_iff₀ hc).mp hn))
  have hfloor : Tendsto (fun N => (⌊exp (t N)⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp ht))
  filter_upwards [hfloor.eventually_ge_atTop 2, hfloor.eventually_ge_atTop (1/(1-e))] with N hm hu
  let M := ⌊exp (t N)⌋₊
  change (2:ℝ) ≤ M at hm
  change 1/(1-e) ≤ (M:ℝ) at hu
  have hM : 2 ≤ M := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < M := by linarith only [hm]
  have he' : e ∈ thresholds M := by
    have h : 1/(M:ℝ) ≤ 1-e := (div_le_iff₀ hm₀).mpr
      (by linarith only [(div_le_iff₀ hE).mp hu])
    exact ⟨he.1,by linarith only [h]⟩
  have hlog : log M ≤ t N :=
    (log_le_log hm₀ (Nat.floor_le (exp_pos (t N)).le)).trans_eq (log_exp _)
  have htime : delayBound C D l e M ≤ N := by
    apply le_of_mul_le_mul_left _ hc
    refine (threshold_sandwich hc hD hl hM he').2.2.trans ?_
    have h := mul_le_mul_of_nonneg_left
      (show log M + log (1/e) ≤ N*C/(1-e) from le_sub_iff_add_le.mp hlog) hE.le
    rw [mul_div_cancel₀ _ hE.ne',mul_comm N C] at h
    exact h
  have hround : exp (t N) ≤ (M:ℝ)*2 := by
    have h : exp (t N) < (M:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hm,h]
  have hh := log_le_log (exp_pos _) hround
  rw [log_exp,log_mul hm₀.ne' (by norm_num)] at hh
  exact ⟨M,⟨hM,he',htime⟩,sub_le_iff_le_add.mpr hh⟩

/-- The largest integer passing the optimized PPV test lies within a
constant of the first-order expression on the logarithmic scale. -/
theorem optimized_bounds (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    (he : e ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℝ in atTop,
      IsGreatest (permitted C D l e N) (sSup (permitted C D l e N)) ∧
      N*C/(1-e) - log (1/e) - log 2 ≤ logUpper C D l e N ∧
      logUpper C D l e N < (N*C + binEntropy e)/(1-e) ∧
      ∀ m : ℕ, 0 < m →
        (2 ≤ m → e ∈ thresholds m → delayBound C D l e m ≤ N) →
        log m ≤ logUpper C D l e N := by
  filter_upwards [witness hc hD hl he] with N hN
  obtain ⟨m,hm,hlo⟩ := hN
  have hg := (show (permitted C D l e N).Nonempty from ⟨m,hm⟩).isGreatest_csSup
    (permitted_finite hc hD hl e N)
  have hmp : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm.1)
  refine ⟨hg,hlo.trans (log_le_log hmp (by exact_mod_cast hg.2 hm)),?_,?_⟩
  · rw [mul_comm N C]
    exact finite_upper hc hD hl hg.1
  · intro k hk htest
    apply log_le_log (by exact_mod_cast hk)
    suffices h : k ≤ sSup (permitted C D l e N) by exact_mod_cast h
    by_cases h : k ≤ m
    · exact h.trans (hg.2 hm)
    have hkm : m ≤ k := le_of_not_ge h
    have hk₂ := hm.1.trans hkm
    have hek : e ∈ thresholds k := ⟨he.1,hm.2.1.2.trans
      (sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one hmp
        (by exact_mod_cast hkm : (m:ℝ) ≤ k)) 1)⟩
    exact hg.2 ⟨hk₂,hek,htest hk₂ hek⟩

theorem optimized_fixed_error (hc : 0 < C) (hD : C ≤ D) (hl : l ∈ Set.Ioc (0:ℝ) 1)
    (he : e ∈ Set.Ioo (0:ℝ) 1) :
    (fun N : ℝ => logUpper C D l e N - N*C/(1-e)) =O[atTop] (fun _ : ℝ => (1:ℝ)) := by
  apply IsBigO.of_bound (max (log (1/e)+log 2) (binEntropy e/(1-e)))
  filter_upwards [optimized_bounds hc hD hl he] with N hN
  obtain ⟨_,hlo,hhi,_⟩ := hN
  rw [norm_one,mul_one,Real.norm_eq_abs]
  rw [add_div] at hhi
  exact abs_le.mpr ⟨by linarith only [hlo,le_max_left (log (1/e)+log 2) (binEntropy e/(1-e))],
    by linarith only [hhi,le_max_right (log (1/e)+log 2) (binEntropy e/(1-e))]⟩

/-- The fixed-error comparison in Section I for the channel constants
in the manuscript. This is a result about the optimized numerical bound. -/
theorem channel_comparison {X Y : Type} [Fintype X] [Fintype Y] {W : X → Y → ℝ}
    (hw : mainChannel W) (he : e ∈ Set.Ioo (0:ℝ) 1) :
    (fun N : ℝ => logUpper (capacity W) (cOne W) (lambdaMin W) e N -
      N*capacity W/(1-e)) =O[atTop] (fun _ : ℝ => (1:ℝ)) :=
  optimized_fixed_error hw.2.1 (capacity_lt_cOne hw.1 hw.2.1 hw.2.2).le
    (lambdaMin_pos_le_one hw.1 hw.2.2) he

end VLF.PPV
