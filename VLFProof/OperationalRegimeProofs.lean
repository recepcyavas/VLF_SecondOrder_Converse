module

public import VLFProof.RegimeExpansionProofs

/-!
# Operational consequences of (29) and (30)–(31)

The objective is evaluated at the actual decoder error. The reliability
function uses the actual mean time and allows arbitrary sequences of codes.
The moderate-deviations problem uses the prescribed budget and requires
the rate inequality itself. In both problems the optimal liminf is attained
by a sequence whose normalized log inverse error has a limit.
-/

@[expose] public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology Classical

namespace VLF.Operational
variable {X Y : Type} [Fintype X] [Fintype Y] {W : X → Y → ℝ}

/-- A code with its message count. Validity is imposed in the two optimization domains. -/
structure Entry (X Y : Type) where
  M : ℕ
  code : Code X Y M

def size (d : Entry X Y) := log (d.M : ℝ)
def time (W : X → Y → ℝ) (d : Entry X Y) := mean W d.code
def err (W : X → Y → ℝ) (d : Entry X Y) := error W d.code
def actualRate (W : X → Y → ℝ) (s : ℕ → Entry X Y) (j : ℕ) :=
  size (s j) / time W (s j)
def exponent (W : X → Y → ℝ) (T : ℕ → ℝ) (s : ℕ → Entry X Y) (j : ℕ) :=
  log (1 / err W (s j)) / T j

/-- Finite initial segments do not affect any limit or liminf. -/
def reliabilityFamily (W : X → Y → ℝ) (R : ℝ) (s : ℕ → Entry X Y) : Prop :=
  (∀ᶠ j in atTop, regular W (s j).code ∧ err W (s j) ∈ Set.Ioo (0 : ℝ) 1) ∧
  Tendsto (fun j => err W (s j)) atTop (𝓝 0) ∧
  Tendsto (fun j => time W (s j)) atTop atTop ∧
  Tendsto (actualRate W s) atTop (𝓝 R)

def reliabilityExponent (W : X → Y → ℝ) (s : ℕ → Entry X Y) :=
  exponent W (fun j => time W (s j)) s

def backoff (r : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => (n : ℝ) * r n / log n) atTop atTop

def moderateFamily (W : X → Y → ℝ) (r : ℕ → ℝ) (s : ℕ → Entry X Y) : Prop :=
  (∀ᶠ n in atTop, regular W (s n).code ∧ time W (s n) ≤ n ∧
    capacity W - r n ≤ size (s n) / (n : ℝ)) ∧
  Tendsto (fun n => err W (s n)) atTop (𝓝 0)

def moderateExponent (W : X → Y → ℝ) (r : ℕ → ℝ) :=
  exponent (X := X) (Y := Y) W (fun n => (n : ℝ) * r n)

/-- The first clause expresses the maximum of the liminf exponents.
The second gives an eventual converse, ruling out an infinite exponent.
The last gives a code sequence attaining the value with an ordinary limit. -/
def optimal {α : Type} (P : α → Prop) (f : α → ℕ → ℝ) (q : ℝ) : Prop :=
  IsGreatest {a : ℝ | ∃ s, P s ∧ liminf (f s) atTop = a} q ∧
  (∀ s, P s → (∀ᶠ j in atTop, 0 ≤ f s j) ∧
    ∀ b : ℝ, q < b → ∀ᶠ j in atTop, f s j < b) ∧
  ∃ s, P s ∧ Tendsto (f s) atTop (𝓝 q)

def burnashev (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ R ∈ Set.Ioo (0 : ℝ) (capacity W),
    optimal (reliabilityFamily W R) (reliabilityExponent W) (cOne W * (1 - R / capacity W))

def moderate (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ r, backoff r →
    optimal (moderateFamily W r) (moderateExponent W r) (cOne W / capacity W)

private theorem optimal_of_bounds {α : Type} {P : α → Prop} {f : α → ℕ → ℝ} {q : ℝ}
    (converse : ∀ s, P s → (∀ᶠ j in atTop, 0 ≤ f s j) ∧
      ∀ b : ℝ, q < b → ∀ᶠ j in atTop, f s j < b)
    (attain : ∃ s, P s ∧ Tendsto (f s) atTop (𝓝 q)) : optimal P f q := by
  refine ⟨⟨?_,?_⟩,converse,attain⟩
  · obtain ⟨s,hs,ht⟩ := attain
    exact ⟨s,hs,ht.liminf_eq⟩
  · rintro _ ⟨s,hs,rfl⟩
    obtain ⟨hn,hu⟩ := converse s hs
    apply liminf_le_of_le (isBoundedUnder_of_eventually_ge hn)
    intro b hb
    by_contra! h
    obtain ⟨j,hj,hj'⟩ := (hb.and (hu b h)).exists
    exact (not_lt.mpr hj) hj'

private theorem choose_tail {α : Type} {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ d, P n d) : ∃ s : ℕ → α, ∀ᶠ n in atTop, P n (s n) := by
  obtain ⟨m,d,_⟩ := h.exists
  let _ : Nonempty α := ⟨d⟩
  refine ⟨fun n => Classical.epsilon (P n), h.mono fun n hn => ?_⟩
  exact Classical.epsilon_spec hn

private theorem attain_budget (hw : mainChannel W) {n : ℕ} {e : ℝ} (hn : 0 < n)
    (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : Entry X Y, regular W d.code ∧ time W d ≤ n ∧ err W d ≤ e ∧
      size d = logM W n e := by
  obtain ⟨d,_,_,hd,ht,hp⟩ :=
    (operationalMaximum_proof W hw.1 n e (by exact_mod_cast hn) ⟨he.1.le,he.2⟩).1
  exact ⟨⟨_,d⟩,hd,ht,hp,rfl⟩

private theorem budget_bound (hw : mainChannel W) {n : ℕ} {e : ℝ} (hn : 0 < n)
    (he : e ∈ Set.Ioo (0 : ℝ) 1) {d : Entry X Y} (hd : regular W d.code)
    (ht : time W d ≤ n) (hp : err W d ≤ e) : size d ≤ logM W n e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : d.M ≤ mStar W n e :=
    (operationalMaximum_proof W hw.1 n e hn' ⟨he.1.le,he.2⟩).2
      ⟨d.code,hn',⟨he.1.le,he.2.le⟩,hd,ht,hp⟩
  exact log_le_log (by exact_mod_cast hd.1) (by exact_mod_cast hm)

private theorem target_mem {z : ℝ} (hz : 0 < z) :
    exp (-z) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hz)⟩

private theorem above_target {p a t : ℝ} (ht : 0 < t) (h : exp (-(a*t)) < p) :
    log (1/p) / t < a := by
  have hp := (exp_pos _).trans h
  have hlog := log_lt_log (exp_pos _) h
  rw [log_exp] at hlog
  rw [div_lt_iff₀ ht,one_div,log_inv]
  linarith only [hlog]

private theorem below_target {p a t : ℝ} (ht : 0 < t) (hp : 0 < p)
    (h : p ≤ exp (-(a*t))) : a ≤ log (1/p) / t := by
  have hlog := log_le_log hp h
  rw [log_exp] at hlog
  rw [le_div_iff₀ ht,one_div,log_inv]
  linarith only [hlog]

private theorem exp_nonneg {p t : ℝ} (ht : 0 < t) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ log (1/p) / t := by
  rw [one_div,log_inv]
  exact div_nonneg (neg_nonneg.mpr (log_nonpos hp.1.le hp.2.le)) ht.le

private theorem cOne_pos (hw : mainChannel W) : 0 < cOne W :=
  hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)

private theorem exp_rate (hu : uniformExpansion W) (hw : mainChannel W) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) (cOne W)) :
    Tendsto (fun n : ℕ => logM W n (exp (-(a*n))) / n) atTop
      (𝓝 (capacity W * (1 - a / cOne W))) := by
  have h := exponentialError_of_uniform W hu hw a ha
    (fun n => exp (-(a*(n:ℝ)))) (fun _ => 0) (isLittleO_zero _ _) (by simp [neg_mul])
  have hh := h.tendsto_div_nhds_zero.add
    (tendsto_const_nhds (x := capacity W * (1 - a/cOne W)))
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change (logM W n (exp (-(a*n))) - n*capacity W*(1-a/cOne W))/n +
    capacity W*(1-a/cOne W) = _
  rw [sub_div,mul_assoc, mul_div_cancel_left₀ _ hn'.ne',sub_add_cancel]

private theorem ceil_ratio {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    Tendsto (fun j => (⌈T j⌉₊ : ℝ) / T j) atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    exact (one_le_div hj).mpr (Nat.le_ceil _)
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
    have hb := (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hj.le).le hj.le)
    rw [add_div,div_self hj.ne'] at hb
    exact hb

/-! ## Burnashev's reliability function -/

private theorem critical_exponent {R : ℝ} (hw : mainChannel W) (hR : R ∈ Set.Ioo (0 : ℝ) (capacity W)) :
    let a := cOne W * (1 - R / capacity W)
    a ∈ Set.Ioo (0 : ℝ) (cOne W) ∧ capacity W * (1 - a / cOne W) = R := by
  have hc := hw.2.1
  have hc1 := cOne_pos hw
  have hx := div_pos hR.1 hc
  have hy := (div_lt_one hc).mpr hR.2
  refine ⟨⟨mul_pos hc1 (sub_pos.mpr hy),mul_lt_of_lt_one_right hc1 (sub_lt_self _ hx)⟩,?_⟩
  rw [mul_div_cancel_left₀ _ hc1.ne', sub_sub_cancel, mul_div_cancel₀ _ hc.ne']

/-- The rate test uses ⌈E τ⌉ and then removes the rounding in the limit. -/
private theorem reliability_test (hu : uniformExpansion W) (hw : mainChannel W) {R : ℝ}
    (hR : R ∈ Set.Ioo (0 : ℝ) (capacity W)) {s : ℕ → Entry X Y}
    (hd : ∀ᶠ j in atTop, regular W (s j).code)
    (ht : Tendsto (fun j => time W (s j)) atTop atTop)
    (hr : Tendsto (actualRate W s) atTop (𝓝 R))
    (b : ℝ) (hb : cOne W * (1 - R / capacity W) < b) :
    ∀ᶠ j in atTop, exp (-(b*time W (s j))) < err W (s j) := by
  obtain ⟨ha,heq⟩ := critical_exponent hw hR
  obtain ⟨a,ha₁,ha₂⟩ := exists_between (lt_min hb ha.2)
  obtain ⟨hab,hac⟩ := lt_min_iff.mp ha₂
  have ha' := ha.1.trans ha₁
  let t := fun j => time W (s j)
  let k := fun j => ⌈t j⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp ht
  have hceil := ceil_ratio ht
  have haR : capacity W * (1-a/cOne W) < R := by
    apply lt_of_lt_of_eq _ heq
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left (div_lt_div_of_pos_right ha₁ (cOne_pos hw)) _) hw.2.1
  have hrate := ((exp_rate hu hw ⟨ha',hac⟩).comp hk).mul hceil
  rw [mul_one] at hrate
  have hround := hceil.const_mul a
  rw [mul_one] at hround
  filter_upwards [hd, ht.eventually (eventually_gt_atTop 0),
    hk.eventually (eventually_gt_atTop 0), hrate.eventually_lt hr haR,
    hround.eventually (gt_mem_nhds hab)] with j hdj htj hkj hlt hsmall
  have hkj' : (0:ℝ) < k j := by exact_mod_cast hkj
  change a*((k j : ℝ)/t j) < b at hsmall
  rw [← mul_div_assoc,div_lt_iff₀ htj] at hsmall
  by_contra! hp
  have he := hp.trans (exp_le_exp.mpr (neg_le_neg hsmall.le))
  have hbound := budget_bound hw hkj (target_mem (mul_pos ha' hkj')) hdj (Nat.le_ceil _) he
  change logM W (k j) (exp (-(a*k j))) / k j * ((k j : ℝ)/t j) <
    size (s j)/t j at hlt
  rw [div_mul_div_cancel₀ hkj'.ne'] at hlt
  exact (not_lt.mpr (div_le_div_of_nonneg_right hbound htj.le)) hlt

/-- A maximizing code at the target error cannot save a fixed fraction
of its budget. If it did, applying (29) at ⌈u n⌉ for a fixed u < 1
would reduce its asymptotic rate from R to u R. -/
private theorem full_budget (hw : mainChannel W) {R a : ℝ}
    (hR : 0 < R) (ha : 0 < a)
    (hmax : Tendsto (fun n : ℕ => logM W n (exp (-(a*n))) / n) atTop (𝓝 R))
    {s : ℕ → Entry X Y}
    (hd : ∀ᶠ n in atTop, regular W (s n).code ∧ time W (s n) ≤ n ∧
      err W (s n) ≤ exp (-(a*n)) ∧ size (s n) = logM W n (exp (-(a*n)))) :
    Tendsto (fun n : ℕ => time W (s n) / n) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨u,hu₁,hu₂⟩ := exists_between (max_lt hb (show (0:ℝ)<1 by norm_num))
    obtain ⟨hbu,hup⟩ := max_lt_iff.mp hu₁
    let k := fun n : ℕ => ⌈u*(n:ℝ)⌉₊
    have ht := hn.const_mul_atTop hup
    have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp ht
    have hceil : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 u) := by
      have hh := (ceil_ratio ht).mul_const u
      rw [one_mul] at hh
      refine hh.congr' ?_
      filter_upwards with n
      change (k n : ℝ)/(u*n)*u = _
      rw [div_mul_eq_mul_div, mul_comm _ u, mul_div_mul_left _ _ hup.ne']
    have hrate := (hmax.comp hk).mul hceil
    have hlt : R*u < R := mul_lt_of_lt_one_right hR hu₂
    filter_upwards [hd, hn.eventually (eventually_gt_atTop 0), hk.eventually (eventually_gt_atTop 0),
      hrate.eventually_lt hmax hlt,hceil.eventually (gt_mem_nhds hu₂)] with n hdn hn' hk' hl hklt
    have hk₁ : (0 : ℝ) < k n := by exact_mod_cast hk'
    have hk₂ : (k n : ℝ) < n := (div_lt_one hn').mp hklt
    apply hbu.trans
    rw [lt_div_iff₀ hn']
    by_contra! ht'
    have he := hdn.2.2.1.trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hk₂.le ha.le)))
    have hbound := budget_bound hw hk' (target_mem (mul_pos ha hk₁)) hdn.1
      (ht'.trans (Nat.le_ceil _)) he
    rw [hdn.2.2.2] at hbound
    change logM W (k n) (exp (-(a*k n))) / k n * ((k n:ℝ)/n) < _ at hl
    rw [div_mul_div_cancel₀ hk₁.ne'] at hl
    exact (not_lt.mpr (div_le_div_of_nonneg_right hbound hn'.le)) hl
  · intro b hb
    filter_upwards [hd,hn.eventually (eventually_gt_atTop 0)] with n hdn hn'
    exact ((div_le_one hn').mpr hdn.2.1).trans_lt hb


theorem burnashev_of_uniform (W : X → Y → ℝ) (hu : uniformExpansion W) : burnashev W := by
  intro hw R hR
  let a := cOne W * (1 - R / capacity W)
  obtain ⟨ha,heq⟩ := critical_exponent hw hR
  change a ∈ _ at ha
  apply optimal_of_bounds
  · rintro s ⟨hd,_,ht,hr⟩
    have htp := ht.eventually (eventually_gt_atTop 0)
    constructor
    · filter_upwards [htp,hd] with j hj hdj
      exact exp_nonneg hj hdj.2
    · intro b hb
      filter_upwards [htp,reliability_test hu hw hR (hd.mono fun _ h => h.1) ht hr b hb]
        with j hj hp
      exact above_target hj hp
  · have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hmax := exp_rate hu hw ha
    rw [heq] at hmax
    have hcode : ∀ᶠ n : ℕ in atTop, ∃ d : Entry X Y, regular W d.code ∧ time W d ≤ n ∧
        err W d ≤ exp (-(a*n)) ∧ size d = logM W n (exp (-(a*n))) := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn'
      exact attain_budget hw hn' (target_mem (mul_pos ha.1 (by exact_mod_cast hn')))
    obtain ⟨s,hs⟩ := choose_tail hcode
    have ht' := full_budget hw hR.1 ha.1 hmax hs
    have htp := hn.eventually (eventually_gt_atTop 0)
    have ht : Tendsto (fun j => time W (s j)) atTop atTop := by
      refine (ht'.pos_mul_atTop zero_lt_one hn).congr' ?_
      filter_upwards [htp] with n hn'
      exact div_mul_cancel₀ _ hn'.ne'
    have hr : Tendsto (actualRate W s) atTop (𝓝 R) := by
      have h := hmax.div ht' one_ne_zero
      rw [div_one] at h
      refine h.congr' ?_
      filter_upwards [hs,htp] with n hsn hn'
      change logM W n (exp (-(a*n)))/n / (time W (s n)/n) = size (s n) / time W (s n)
      rw [hsn.2.2.2,div_div_div_cancel_right₀ hn'.ne']
    have htest := reliability_test hu hw hR (hs.mono fun _ h => h.1) ht hr
    have hp : ∀ᶠ n in atTop, 0 < err W (s n) :=
      (htest (a+1) (by change a < _; linarith)).mono fun n h => (exp_pos _).trans h
    have he : Tendsto (fun n => err W (s n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn.const_mul_atTop ha.1)))
        (hp.mono fun _ h => h.le) (hs.mono fun _ h => h.2.2.1)
    refine ⟨s,⟨?_,he,ht,hr⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
    · filter_upwards [hs,hp,he.eventually (gt_mem_nhds zero_lt_one)] with j hj hjp hj1
      exact ⟨hj.1,hjp,hj1⟩
    · intro b hb
      filter_upwards [hs,hp,ht.eventually (eventually_gt_atTop 0)] with j hj hjp hjt
      have hp' := hj.2.2.1.trans
        (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hj.2.1 ha.1.le)))
      exact hb.trans_le (below_target hjt hjp hp')
    · intro b hb
      filter_upwards [htest b hb,ht.eventually (eventually_gt_atTop 0)] with j hj hjt
      exact above_target hjt hj

theorem burnashev_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W)
    (hYT : Ach.yavasTanInput W) : burnashev W :=
  burnashev_of_uniform W (fundamentalExpansion_proof W hEJS hsib hYT).2.2


/-! ## Moderate deviations under the exact rate constraint -/

private theorem backoff_time {r : ℕ → ℝ} (hr : backoff r) :
    Tendsto (fun n : ℕ => (n:ℝ)*r n) atTop atTop := by
  refine (hr.2.2.atTop_mul_atTop₀ log_nat_tendsto_atTop).congr' ?_
  filter_upwards [log_nat_tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  exact div_mul_cancel₀ _ hn.ne'

/-- A target exponent a changes the rate margin on the scale n ρ by 1 − a/(C₁/C). -/
private theorem moderate_test (hu : uniformExpansion W) (hw : mainChannel W) {r : ℕ → ℝ}
    (hr : backoff r) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ =>
      (logM W n (exp (-(a*(n*r n)))) - n*(capacity W-r n)) / (n*r n))
      atTop (𝓝 (1 - a/(cOne W/capacity W))) := by
  let q := cOne W / capacity W
  let b := a / q
  let e := fun n : ℕ => exp (-(a*(n*r n)))
  have hq : 0 < q := div_pos (cOne_pos hw) hw.2.1
  have hb : 0 < b := div_pos ha hq
  have hback : Tendsto (fun n : ℕ => (n:ℝ)*(b*r n)/log n) atTop atTop := by
    refine (hr.2.2.const_mul_atTop hb).congr' ?_
    filter_upwards with n
    change b*(n*r n/log n) = _
    ring
  have herr : (fun n : ℕ => log (1 / e n) - cOne W/capacity W*n*(b*r n)) =o[atTop]
      (fun n : ℕ => (n:ℝ)*(b*r n)) := by
    have heq : (fun n : ℕ => log (1 / e n) - cOne W/capacity W*n*(b*r n)) =
        (fun _ => (0:ℝ)) := by
      funext n
      change log (1 / exp (-(a*(n*r n)))) - q*n*(a/q*r n) = 0
      rw [one_div,log_inv,log_exp,neg_neg]
      field_simp
      ring
    rw [heq]
    exact isLittleO_zero _ _
  have h := moderateDeviations_of_uniform W hu hw (fun n => b*r n) e
    (fun n hn => mul_pos hb (hr.1 n hn))
    (by simpa only [mul_zero] using hr.2.1.const_mul b) hback
    (Eventually.of_forall fun _ => exp_pos _) herr
  have hh := (h.tendsto_div_nhds_zero.mul_const b).add
    (tendsto_const_nhds (x := 1-b))
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp := hr.1 n hn
  change (logM W n (e n) - n*(capacity W-b*r n))/(n*(b*r n))*b+(1-b) =
    (logM W n (e n) - n*(capacity W-r n))/(n*r n)
  field_simp
  ring

private theorem moderate_converse (hu : uniformExpansion W) (hw : mainChannel W) {r : ℕ → ℝ}
    (hr : backoff r) {s : ℕ → Entry X Y}
    (hs : ∀ᶠ n in atTop, regular W (s n).code ∧ time W (s n) ≤ n ∧
      capacity W - r n ≤ size (s n) / (n : ℝ))
    {a : ℝ} (ha : cOne W/capacity W < a) :
    ∀ᶠ n in atTop, exp (-(a*(n*r n))) < err W (s n) := by
  have hq := div_pos (cOne_pos hw) hw.2.1
  have hlt := sub_neg.mpr ((one_lt_div hq).mpr ha)
  have ht := (moderate_test hu hw hr (hq.trans ha)).eventually (gt_mem_nhds hlt)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht,hs] with n hn h hn'
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hT := mul_pos hnp (hr.1 n hn)
  rw [div_lt_iff₀ hT,zero_mul] at h
  have hsmall := sub_neg.mp h
  by_contra! hp
  have hbound := budget_bound hw hn (target_mem (mul_pos (hq.trans ha) hT)) hn'.1 hn'.2.1 hp
  have hsize := (le_div_iff₀ hnp).mp hn'.2.2
  rw [mul_comm] at hsize
  exact (not_lt.mpr (hsize.trans hbound)) hsmall

private theorem moderate_witness (hu : uniformExpansion W) (hw : mainChannel W) {r : ℕ → ℝ}
    (hr : backoff r) {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) (cOne W/capacity W)) :
    ∀ᶠ n : ℕ in atTop, ∃ d : Entry X Y, regular W d.code ∧ time W d ≤ n ∧
      capacity W - r n ≤ size d / n ∧ err W d ≤ exp (-(a*(n*r n))) := by
  have hq := div_pos (cOne_pos hw) hw.2.1
  have hlt := sub_pos.mpr ((div_lt_one hq).mpr ha.2)
  have ht := (moderate_test hu hw hr ha.1).eventually (lt_mem_nhds hlt)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht] with n hn h
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hT := mul_pos hnp (hr.1 n hn)
  have hlarge := sub_pos.mp ((div_pos_iff_of_pos_right hT).mp h)
  obtain ⟨d,hd,ht',he,hL⟩ := attain_budget hw hn (target_mem (mul_pos ha.1 hT))
  refine ⟨d,hd,ht',?_,he⟩
  rw [le_div_iff₀ hnp,mul_comm,hL]
  exact hlarge.le

/-- Choose a feasible trial at each budget. Every fixed trial eventually remains
feasible, so the highest feasible trial index bounded by n tends to infinity. -/
private theorem diagonal {P : ℕ → ℕ → Prop} (hP : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P (k n) n := by
  let k := fun n => Nat.findGreatest (fun i => P i n) n
  refine ⟨k,tendsto_atTop.mpr ?_,?_⟩
  · intro i
    filter_upwards [eventually_ge_atTop i,hP i] with n hn hi
    exact Nat.le_findGreatest hn hi
  · filter_upwards [hP 0] with n hn
    exact Nat.findGreatest_spec (P := fun i => P i n) (Nat.zero_le n) hn


theorem moderate_of_uniform (W : X → Y → ℝ) (hu : uniformExpansion W) : moderate W := by
  intro hw r hr
  let q := cOne W / capacity W
  let T := fun n : ℕ => (n:ℝ)*r n
  have hq : 0 < q := div_pos (cOne_pos hw) hw.2.1
  have ht : Tendsto T atTop atTop := backoff_time hr
  have ht' := ht.eventually (eventually_gt_atTop 0)
  have hbig : cOne W/capacity W < q+1 := lt_add_one q
  apply optimal_of_bounds
  · rintro s ⟨hs,he⟩
    constructor
    · filter_upwards [moderate_converse hu hw hr hs hbig,ht',
        he.eventually (gt_mem_nhds zero_lt_one)] with n hn hn' he'
      exact exp_nonneg hn' ⟨(exp_pos _).trans hn,he'⟩
    · intro b hb
      filter_upwards [moderate_converse hu hw hr hs hb,ht'] with n hn hn'
      exact above_target hn' hn
  · let a := fun i : ℕ => q - q / ((i:ℝ)+2)
    have ha (i : ℕ) : a i ∈ Set.Ioo (0:ℝ) (cOne W/capacity W) := by
      have hi : (1:ℝ) < (i:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have hip := zero_lt_one.trans hi
      exact ⟨sub_pos.mpr (div_lt_self hq hi),sub_lt_self _ (div_pos hq hip)⟩
    have hat : Tendsto a atTop (𝓝 q) := by
      have hadd : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
        tendsto_atTop_mono' atTop (Eventually.of_forall fun i => le_add_of_nonneg_right (by norm_num))
          (tendsto_natCast_atTop_atTop (R := ℝ))
      have hdiv := (tendsto_const_nhds (x := q)).div_atTop hadd
      simpa only [sub_zero] using (tendsto_const_nhds (x := q)).sub hdiv
    obtain ⟨k,hk,hchoice⟩ := diagonal (fun i => moderate_witness hu hw hr (ha i))
    obtain ⟨s,hs⟩ := choose_tail hchoice
    have hs' : ∀ᶠ n in atTop, regular W (s n).code ∧ time W (s n) ≤ n ∧
      capacity W - r n ≤ size (s n) / (n : ℝ) :=
      hs.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
    have hp := (moderate_converse hu hw hr hs' hbig).mono
      fun n h => (exp_pos _).trans h
    have hk' := hat.comp hk
    have hexp := tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hk'.pos_mul_atTop hq ht))
    have he : Tendsto (fun n => err W (s n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (hp.mono fun _ h => h.le) (hs.mono fun _ h => h.2.2.2)
    refine ⟨s,⟨hs',he⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
    · intro b hb
      filter_upwards [hk'.eventually (lt_mem_nhds hb),ht',hp,hs] with n hn htpos hp' hsₙ
      exact hn.trans_le (below_target htpos hp' hsₙ.2.2.2)
    · intro b hb
      filter_upwards [moderate_converse hu hw hr hs' hb,ht'] with n hn hn'
      exact above_target hn' hn

theorem moderate_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W)
    (hYT : Ach.yavasTanInput W) : moderate W :=
  moderate_of_uniform W (fundamentalExpansion_proof W hEJS hsib hYT).2.2


/-- The backoff condition in the older moderate-deviations theorem implies
the weaker condition used in (30)–(31). -/
theorem backoff_of_sqrt {r : ℕ → ℝ} (hp : ∀ n, 0 < n → 0 < r n)
    (h0 : Tendsto r atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => √(n:ℝ)*r n) atTop atTop) : backoff r := by
  refine ⟨hp,h0,tendsto_atTop_mono' atTop ?_ hs⟩
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound zero_lt_one)
  filter_upwards [hlog,log_nat_tendsto_atTop.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with n hn hln hn'
  have hnn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hle : log (n:ℝ) ≤ √(n:ℝ) := by
    change ‖log (n:ℝ)‖ ≤ (1:ℝ)*‖(n:ℝ)^((1:ℝ)/2)‖ at hn
    rw [← sqrt_eq_rpow,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hln,abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hn
  apply (le_div_iff₀ hln).mpr
  calc
    _ ≤ √(n:ℝ)*r n*√(n:ℝ) :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.sqrt_nonneg _) (hp n hn').le)
    _ = (n:ℝ)*r n := by rw [mul_right_comm,Real.mul_self_sqrt hnn]

theorem truongTan_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W)
    (hYT : Ach.yavasTanInput W) (hw : mainChannel W) (r : ℕ → ℝ)
    (hp : ∀ n, 0 < n → 0 < r n) (h0 : Tendsto r atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => √(n:ℝ)*r n) atTop atTop) :
    optimal (moderateFamily W r) (moderateExponent W r) (cOne W / capacity W) :=
  moderate_proof W hEJS hsib hYT hw r (backoff_of_sqrt hp h0 hs)

end VLF.Operational
