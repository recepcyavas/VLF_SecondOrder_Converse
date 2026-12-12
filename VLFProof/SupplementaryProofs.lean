module

public import VLFProof.DivergenceProofs
public import VLFProof.PosteriorMartingaleProofs
public import VLFProof.OperationalRegimeProofs

/-! Additional pointwise and asymptotic claims of Sections I, II and V-B. -/
@[expose] public noncomputable section
open InfoTheory Real Filter
open scoped Classical Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

/-- The quantitative inequality following (13), including zero input weights. -/
theorem mutualInfo_le_collision_gap {W : X → Y → ℝ} (hw : IsChannel W) (hf : finiteCOne W)
    {p : X → ℝ} (hp : IsPMF p) :
    mutualInfoOf p W ≤ cOne W * (1 - ∑ i, (p i)^2) := by
  rw [mutualInfoOf_eq_sum_relEntropy hp hw]
  calc
    _ ≤ ∑ i, p i * ((1-p i)*cOne W) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rowOutput_le_one_sub_mul_cOne hp hw hf i) (hp.nonneg i)
    _ = _ := by
      simp_rw [← mul_assoc,mul_sub,mul_one,← sq]
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,hp.sum_eq_one,mul_comm,mul_sub,mul_one]

private def potentialTerm (x : ℝ) := x * log (1 / (1-x))

/-- Write −x log(1−x) as the sum of −log(1−x) and (1−x) log(1−x). -/
private theorem strict_potential_term {x y a b : ℝ} (hx : x < 1) (hy : y < 1)
    (hne : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    potentialTerm (a*x+b*y) < a*potentialTerm x + b*potentialTerm y := by
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  have he := strictConcaveOn_log_Ioi.2 (show 1-x ∈ Set.Ioi (0:ℝ) from hx')
    (show 1-y ∈ Set.Ioi (0:ℝ) from hy') (by intro he; exact hne (by linarith)) ha hb hab
  have hf := convexOn_mul_log.2 (show 1-x ∈ Set.Ici (0:ℝ) from hx'.le)
    (show 1-y ∈ Set.Ici (0:ℝ) from hy'.le) ha.le hb.le hab
  have hr : a*(1-x)+b*(1-y) = 1-(a*x+b*y) := by linarith only [hab]
  simp only [smul_eq_mul,hr] at he hf
  simp only [potentialTerm,one_div,log_inv]
  linarith only [he,hf]

/-- Strict convexity of the potential on the interior probability simplex. -/
theorem potential_strictConvexOn (M : ℕ) :
    StrictConvexOn ℝ {p : Fin M → ℝ | interior p} potential := by
  constructor
  · intro p hp q hq a b ha hb hab
    change interior p at hp
    change interior q at hq
    change interior (a • p + b • q)
    have hpos (i : Fin M) : 0 < a*p i + b*q i := by
      rcases ha.eq_or_lt with h | h
      · rw [← h,zero_mul,zero_add]
        exact mul_pos (by linarith only [h,hab]) (hq.2 i).1
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hp.2 i).1) (mul_nonneg hb (hq.1.nonneg i))
    refine ⟨⟨fun i => (hpos i).le,?_⟩,fun i => ⟨hpos i,?_⟩⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,hp.1.sum_eq_one,hq.1.sum_eq_one,mul_one,hab]
    · change a*p i + b*q i < 1
      rcases ha.eq_or_lt with h | h
      · have hb' : b=1 := by linarith only [h,hab]
        simpa only [← h,zero_mul,zero_add,hb',one_mul] using (hq.2 i).2
      · have h1 := mul_lt_of_lt_one_right h (hp.2 i).2
        have h2 := mul_le_of_le_one_right hb (hq.1.le_one i)
        linarith only [h1,h2,hab]
  · intro p hp q hq hne a b ha hb hab
    change interior p at hp
    change interior q at hq
    obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
      by_contra! h
      exact hne (funext h)
    simp only [potential,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    have hstrict (j : Fin M) (hj : p j ≠ q j) :=
      strict_potential_term (hp.2 j).2 (hq.2 j).2 hj ha hb hab
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,hstrict i hi⟩
    by_cases hj : p j = q j
    · rw [hj,← add_mul,hab,one_mul,← add_mul,hab,one_mul]
    · exact (hstrict j hj).le

/-- At every positive-information use the posterior changes with positive
conditional probability, even without a common-support assumption. -/
theorem posterior_moves {W : X → Y → ℝ} (hw : dmc W)
    {p : Fin M → ℝ} (hp : IsPMF p) (x : Fin M → X) (hi : 0 < mutualInfoOf p (W ∘ x)) :
    0 < updateAvg p (W ∘ x) (fun q => flag (q ≠ p)) := by
  let P := W ∘ x
  have hq := outDist_isPMF hp (show IsChannel P from fun _ => hw.2.2 _)
  obtain ⟨y,hy,hne⟩ : ∃ y, 0 < outDist p P y ∧ posterior p P y ≠ p := by
    by_contra! h
    have hzero : change p P entropy = 0 := by
      have hterm (y : Y) : entropy (posterior p P y) * outDist p P y =
          entropy p * outDist p P y := by
        rcases (hq.nonneg y).eq_or_lt with hy|hy
        · rw [← hy,mul_zero,mul_zero]
        · rw [h y hy]
      unfold change updateAvg expect
      simp_rw [hterm,← Finset.mul_sum,hq.sum_eq_one,mul_one,sub_self]
    have he := (oneStepShannon_proof W hw M p x hp).1
    rw [show change p (W ∘ x) entropy = 0 from hzero,neg_zero] at he
    exact hi.ne he
  unfold updateAvg expect
  apply Finset.sum_pos'
  · intro z _
    exact mul_nonneg (show 0 ≤ flag (posterior p P z ≠ p) from
      by unfold flag; split <;> norm_num) (hq.nonneg z)
  · refine ⟨y,Finset.mem_univ _,?_⟩
    change 0 < flag (posterior p P y ≠ p) * outDist p P y
    rwa [flag,ite_eq_left hne,one_mul]

/-- The three local facts motivating the split before Lemma 6. -/
theorem capacity_use {W : X → Y → ℝ} (hw : mainChannel W) (hE : ejsInput Y)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X)
    (hi : mutualInfoOf p (W ∘ x) = capacity W) :
    0 < updateAvg p (W ∘ x) (fun q => flag (q ≠ p)) ∧
    (∀ i, updateAvg p (W ∘ x) (fun q => q i) = p i) ∧
    0 < change p (W ∘ x) potential ∧ capacity W - mutualInfoOf p (W ∘ x) = 0 :=
  ⟨posterior_moves hw.1 hp.1 x (hi.symm ▸ hw.2.1),
    posterior_mean hp.1 (fun _ => hw.1.2.2 _),potential_drift_strict hw hE hp x hi⟩


namespace Operational

/-- Normalized log inverse error in the moderate-deviations regime. -/
def normalized (r e : ℕ → ℝ) (n : ℕ) := log (1 / e n) / ((n:ℝ) * r n)

theorem polynomial_normalized {r : ℕ → ℝ} (hr : backoff r) {β : ℝ} (_hβ : 0 < β) :
    let e := fun n : ℕ => (n:ℝ)^(-β)
    Tendsto (normalized r e) atTop (𝓝 0) ∧ liminf (normalized r e) atTop = 0 := by
  let e := fun n : ℕ => (n:ℝ)^(-β)
  have hh := (tendsto_inv_atTop_zero.comp hr.2.2).const_mul β
  rw [mul_zero] at hh
  have h : Tendsto (normalized r e) atTop (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    change β * (((n:ℝ)*r n / log n)⁻¹) = log (1/((n:ℝ)^(-β)))/(n*r n)
    rw [one_div,log_inv,log_rpow hn',inv_div]
    ring
  exact ⟨h,h.liminf_eq⟩

/-- A strictly positive eventual lower bound is sufficient. This also covers
a normalized exponent tending to positive infinity. -/
theorem superpolynomial_of_lower {r e : ℕ → ℝ} (hr : backoff r)
    (he : ∀ᶠ n in atTop, 0 < e n) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᶠ n in atTop, c < normalized r e n) :
    ∀ β : ℝ, 0 < β → Tendsto (fun n : ℕ => (n:ℝ)^β * e n) atTop (𝓝 0) := by
  intro β _hβ
  have ht := (hr.2.2.const_mul_atTop hc).eventually (eventually_gt_atTop (β+1))
  have hn := eventually_gt_atTop (0:ℕ)
  have hbound : ∀ᶠ n : ℕ in atTop, log ((n:ℝ)^β * e n) < log ((n:ℝ)⁻¹) := by
    filter_upwards [he,hlow,ht,hn,log_nat_tendsto_atTop.eventually (eventually_gt_atTop 0)]
      with n hen hb ht' hn' hln
    have hp : (0:ℝ) < n := by exact_mod_cast hn'
    have hrp := hr.1 n hn'
    change c < log (1 / e n)/(n*r n) at hb
    rw [one_div,log_inv,lt_div_iff₀ (mul_pos hp hrp)] at hb
    change β+1 < c*((n:ℝ)*r n/log n) at ht'
    rw [← mul_div_assoc,lt_div_iff₀ hln] at ht'
    rw [log_mul (rpow_pos_of_pos hp _).ne' hen.ne',log_rpow hp,log_inv]
    linarith only [ht',hb]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · filter_upwards [he] with n hen
    exact mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) hen.le
  · filter_upwards [he,hbound,hn] with n hen hb hn'
    have hp : (0:ℝ) < n := by exact_mod_cast hn'
    exact ((log_lt_log_iff (mul_pos (rpow_pos_of_pos hp β) hen) (inv_pos.mpr hp)).mp hb).le

/-- The positive-liminf observation in Section I, for probabilities in (0,1]. -/
theorem superpolynomial_of_liminf {r e : ℕ → ℝ} (hr : backoff r)
    (he : ∀ᶠ n in atTop, e n ∈ Set.Ioc (0:ℝ) 1)
    (h : 0 < liminf (normalized r e) atTop) :
    ∀ β : ℝ, 0 < β → Tendsto (fun n : ℕ => (n:ℝ)^β * e n) atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, 0 ≤ normalized r e n := by
    filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hen hn
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    unfold normalized
    rw [one_div,log_inv]
    exact div_nonneg (neg_nonneg.mpr (log_nonpos hen.1.le hen.2)) (mul_pos hp (hr.1 n hn)).le
  obtain ⟨c,hc,hc'⟩ := exists_between h
  exact superpolynomial_of_lower hr (he.mono fun _ hn => hn.1) hc
    (eventually_lt_of_lt_liminf hc' (isBoundedUnder_of_eventually_ge hb))

/-- The extended-real reading includes a liminf of positive infinity. -/
theorem superpolynomial_of_extended_liminf {r e : ℕ → ℝ} (hr : backoff r)
    (he : ∀ᶠ n in atTop, 0 < e n)
    (h : 0 < liminf (fun n => (normalized r e n : EReal)) atTop) :
    ∀ β : ℝ, 0 < β → Tendsto (fun n : ℕ => (n:ℝ)^β * e n) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real h
  have hc₀ : (0:ℝ) < c := EReal.coe_lt_coe_iff.mp hc
  exact superpolynomial_of_lower hr he hc₀
    ((eventually_lt_of_lt_liminf hc').mono fun _ hh => EReal.coe_lt_coe_iff.mp hh)

end Operational

end VLF
