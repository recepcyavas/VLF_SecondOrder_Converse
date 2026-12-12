module

public import VLFProof.ComparisonExampleProofs
public import VLFProof.FirstOrderPolarProofs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! ## The entropy comparisons surrounding (84)–(87) -/
@[expose] public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Classical Topology
namespace VLF.OrderComparison

variable {M : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

/-- The candidate extremizer at a fixed MAP error t. -/
def flat (i : Fin M) (t : ℝ) : Fin M → ℝ :=
  fun j => if j = i then 1 - t else t / ((M:ℝ) - 1)

private theorem flat_sum (i : Fin M) (t : ℝ) (f : ℝ → ℝ) :
    ∑ j, f (flat i t j) = f (1-t) + ((M:ℝ)-1)*f (t / ((M:ℝ)-1)) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrem : ∑ j ∈ Finset.univ.erase i, f (flat i t j) =
      ∑ _j ∈ Finset.univ.erase i, f (t / ((M:ℝ)-1)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [flat,(Finset.mem_erase.mp hj).1]
  rw [hrem,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin,Nat.cast_sub i.isLt.pos,Nat.cast_one]
  simp [flat,add_comm]

theorem map_error_range {p : Fin M → ℝ} (hp : IsPMF p) :
    θ p ∈ Set.Icc (0:ℝ) (1 - 1 / (M:ℝ)) ∧ θ p < 1 := by
  obtain ⟨i,hi⟩ := exists_pos_of_isPMF hp
  have hm : (0:ℝ) < M := by exact_mod_cast i.isLt.pos
  have hb : 1 ≤ (M:ℝ)*peak p := by
    calc
      1 = ∑ j, p j := hp.sum_eq_one.symm
      _ ≤ ∑ _j : Fin M, peak p :=
        Finset.sum_le_sum fun j _ => le_csSup (Set.finite_range p).bddAbove ⟨j,rfl⟩
      _ = _ := by simp
  have hlo : 1 / (M:ℝ) ≤ peak p := (div_le_iff₀ hm).mpr (by rwa [mul_comm])
  exact ⟨⟨sub_nonneg.mpr (peak_bounds hp).2,sub_le_sub_left hlo _⟩,
    sub_lt_self _ ((one_div_pos.mpr hm).trans_le hlo)⟩

/-- The range includes a point mass and the uniform posterior. -/
theorem flat_valid (hM : 2 ≤ M) (i : Fin M) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) (1 - 1 / (M:ℝ))) :
    IsPMF (flat i t) ∧ θ (flat i t) = t ∧
    entropy (flat i t) = binEntropy t + t*width M := by
  have hm : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hp := zero_lt_one.trans hm
  have hk := sub_pos.mpr hm
  have h1 := sub_le_self (1:ℝ) (one_div_pos.mpr hp).le
  have hsmall : t / ((M:ℝ)-1) ≤ 1-t := by
    have h := (div_le_iff₀ hp).mp (show 1/(M:ℝ) ≤ 1-t by linarith [ht.2])
    apply (div_le_iff₀ hk).mpr
    linarith only [h]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j
    unfold flat
    split
    · exact sub_nonneg.mpr (ht.2.trans h1)
    · exact div_nonneg ht.1 hk.le
  · have h := flat_sum i t id
    simp only [id_eq,mul_div_cancel₀ _ hk.ne',sub_add_cancel] at h
    exact h
  · have hpeak : peak (flat i t) = 1-t := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨i,by simp [flat]⟩,?_⟩
      rintro _ ⟨j,rfl⟩
      unfold flat
      split
      · exact le_rfl
      · exact hsmall
    rw [θ,hpeak,sub_sub_cancel]
  · rw [entropy_eq_sum_negMulLog,flat_sum,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    rcases ht.1.eq_or_lt with h | h
    · simp [← h]
    · unfold negMulLog width
      rw [log_div h.ne' hk.ne']
      field_simp
      ring

/-- Sharpness of Fano and of the Rényi bound at every admissible MAP error.
The distinguished MAP coordinate of the maximizing vector is arbitrary. -/
theorem fixed_peak_maximum (hM : 2 ≤ M) (i : Fin M) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) (1 - 1 / (M:ℝ))) :
    IsPMF (flat i t) ∧ θ (flat i t) = t ∧
    entropy (flat i t) = binEntropy t + t*width M ∧
    ∀ p : Fin M → ℝ, IsPMF p → θ p = t →
      entropy p ≤ entropy (flat i t) ∧ ∀ α : ℝ, 1 < α → renyi α p ≤ renyi α (flat i t) := by
  obtain ⟨hq,hθ,hent⟩ := flat_valid hM i ht
  refine ⟨hq,hθ,hent,?_⟩
  intro p hp ht'
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ p
    (show (Finset.univ : Finset (Fin M)).Nonempty from ⟨i,Finset.mem_univ _⟩)
  have hpeak : peak p = p m := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨m,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hm j (Finset.mem_univ _)
  rw [θ,hpeak] at ht'
  constructor
  · rw [hent,← ht']
    simpa only [width,Fintype.card_fin] using fano_no_side_info hp m
  intro α hα
  let S := Finset.univ.erase m
  let k := (M:ℝ)-1
  have hk : 0 < k := sub_pos.mpr (by exact_mod_cast (show 1 < M by omega))
  have hsum : ∑ j ∈ S, p j = t := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) p (Finset.mem_univ m)
    rw [hp.sum_eq_one] at h
    unfold S
    linarith only [h,ht']
  have hw : ∑ _j ∈ S, (1:ℝ)/k = 1 := by
    unfold S
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ,Fintype.card_fin,Nat.cast_sub i.isLt.pos,Nat.cast_one]
    exact mul_one_div_cancel hk.ne'
  have hj := (convexOn_rpow hα.le).map_sum_le (t := S) (p := p)
    (w := fun _ => (1:ℝ)/k) (fun _ _ => by positivity) hw (fun j _ => hp.nonneg j)
  simp only [smul_eq_mul,← Finset.mul_sum,hsum] at hj
  have hj' := mul_le_mul_of_nonneg_left hj hk.le
  rw [← mul_assoc,mul_one_div_cancel hk.ne',one_mul,show 1/k*t=t/k by ring] at hj'
  have hpower : (∑ j, (flat i t j)^α) ≤ ∑ j, (p j)^α := by
    rw [flat_sum i t (fun z => z^α),← Finset.sum_erase_add _ _ (Finset.mem_univ m),
      show 1-t = p m by linarith only [ht'],add_comm]
    exact add_le_add_left hj' _
  unfold renyi
  have hneg := sub_neg.mpr hα
  apply (div_le_iff_of_neg hneg).mpr
  rw [div_mul_cancel₀ _ hneg.ne]
  exact log_le_log (positive_powerSum hq α) hpower

/-- (84) for the actual stopped code and arbitrary s > 0. -/
theorem order_cost (W : X → Y → ℝ) (hsib : sibsonInput W)
    (hw : dmc W) {p : X → ℝ} (hp : optimal W p) {d : Code X Y M}
    {N e : ℝ} (hd : valid W d N e) {s : ℝ} (hs : 0 < s) :
    log (M:ℝ) - capacity W*N - s*bCh W p ^ 2*N/8 ≤ terminalR W d (1+s) := by
  have hreg := hd.2.2.1
  have hr := stoppedRenyi_proof W hw M d hreg (1+s) (by linarith)
  have hc := sibsonExcess_proof W hsib hw p hp s hs
  let _ : Nonempty X := hw.1
  have hmean : 0 ≤ mean W d := tsum_nonneg fun a =>
    mul_nonneg (mass_nonneg hw.2.2 hreg a) (Nat.cast_nonneg _)
  have hb : 0 ≤ capacity W + s*bCh W p ^ 2/8 :=
    add_nonneg (capacity_nonneg hw.2.2) (by positivity)
  have h := (hr.trans (mul_le_mul_of_nonneg_right hc hmean)).trans
    (mul_le_mul_of_nonneg_left hd.2.2.2.1 hb)
  linarith only [h]


/-- For a < 1 the loss term exceeds every constant times log N when b > 0. -/
theorem large_increment {a b : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : 0 < b) :
    (∀ N : ℝ, 0 < N → N^(-a)*b^2*N/8 = (b^2/8)*N^(1-a)) ∧
    log =o[atTop] fun N : ℝ => N^(-a)*b^2*N/8 := by
  have heq (N : ℝ) (hn : 0 < N) : N^(-a)*b^2*N/8 = (b^2/8)*N^(1-a) := by
    rw [sub_eq_add_neg,rpow_add hn,rpow_one]
    ring
  refine ⟨heq,?_⟩
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr ha.2)).const_mul_right
    (show b^2/8 ≠ 0 by positivity)
  exact h.congr' EventuallyEq.rfl
    ((eventually_gt_atTop (0:ℝ)).mono fun n hn => (heq n hn).symm)

/-- The bound is global, in particular it applies as the argument tends to zero. -/
theorem log_cosh_quadratic (x : ℝ) : 0 ≤ log (cosh x) ∧ log (cosh x) ≤ x^2/2 := by
  refine ⟨log_nonneg (one_le_cosh x),?_⟩
  exact (log_le_log (cosh_pos _) (cosh_le_exp_half_sq x)).trans_eq (log_exp _)

/-- The gain at MAP error one half, using (86). -/
def gain (M : ℕ) (s : ℝ) := log (cosh (s*width M/2)) / s

theorem gain_bounds (M : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ gain M s ∧ gain M s ≤ s*(width M)^2/8 := by
  obtain ⟨hl,hu⟩ := log_cosh_quadratic (s*width M/2)
  refine ⟨div_nonneg hl hs.le, (div_le_iff₀ hs).mpr ?_⟩
  linarith only [hu]

theorem half_example (hM : 3 ≤ M) (i : Fin M) {s : ℝ} (hs : 0 < s) :
    let p := flat i (1/2)
    entropy p - renyi (1+s) p = gain M s ∧
    entropy p - renyi (orderM M) p = kappa * width M / 2 := by
  have he : flat i (1/2) = (fun j => if j=i then 1/2 else 1/(2*((M:ℝ)-1))) := by
    funext j
    unfold flat
    split
    · norm_num
    · rw [div_div]
  dsimp only
  rw [he]
  exact (comparisonExample_proof M hM i s hs).2.2

/-- For M ≥ 3 the logarithms of M and M−1 differ by at most log 2. -/
theorem width_sandwich (hM : 3 ≤ M) :
    0 < width M ∧ log (M:ℝ) - log 2 ≤ width M ∧ width M ≤ log (M:ℝ) := by
  have hm : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0:ℝ) < M := by linarith
  unfold width
  refine ⟨log_pos (by linarith),?_,log_le_log (by linarith) (by linarith)⟩
  rw [← log_div hp.ne' (by norm_num)]
  exact log_le_log (by positivity) (by linarith)

/-- Asymptotic comparisons with log M = Θ(N). The budget N may be real. -/
def linearSize (N : ℕ → ℝ) (m : ℕ → ℕ) (c D : ℝ) : Prop :=
  Tendsto N atTop atTop ∧ 0 < c ∧ 0 < D ∧
  ∀ᶠ j in atTop, c*N j ≤ log (m j:ℝ) ∧ log (m j:ℝ) ≤ D*N j

private theorem width_linear {N : ℕ → ℝ} {m : ℕ → ℕ} {c D : ℝ}
    (h : linearSize N m c D) :
    ∀ᶠ j in atTop, 3 ≤ m j ∧ 0 < N j ∧ 0 < width (m j) ∧
      c*N j/2 ≤ width (m j) ∧ width (m j) ≤ D*N j := by
  have htop := h.1.const_mul_atTop h.2.1
  filter_upwards [h.2.2.2,h.1.eventually (eventually_gt_atTop 0),
    htop.eventually (eventually_gt_atTop (2*log 2))] with j hj hn hlarge
  have hM : 3 ≤ m j := by
    by_contra! hsmall
    have hm : m j = 0 ∨ m j = 1 ∨ m j = 2 := by omega
    have hlog : log (m j:ℝ) ≤ log 2 := by
      rcases hm with hh|hh|hh <;> rw [hh] <;> norm_num <;> exact log_nonneg (by norm_num)
    linarith only [hlog,hlarge,hj.1,log_pos (show (1:ℝ) < 2 by norm_num)]
  obtain ⟨hp,hl,hu⟩ := width_sandwich hM
  exact ⟨hM,hn,hp,by linarith only [hj.1,hl,hlarge],hu.trans hj.2⟩


/-- For a > 1 the hyperbolic-cosine argument vanishes. The entropy gain is
O(N^(2−a)), and N^(2−a) is itself negligible on the log M scale. -/
theorem small_increment {N : ℕ → ℝ} {m : ℕ → ℕ} {c D a : ℝ}
    (h : linearSize N m c D) (ha : 1 < a) :
    Tendsto (fun j => (N j)^(-a)*width (m j)/2) atTop (𝓝 0) ∧
    (fun j => gain (m j) ((N j)^(-a))) =O[atTop] (fun j => (N j)^(2-a)) ∧
    (fun j => (N j)^(2-a)) =o[atTop] (fun j => log (m j:ℝ)) ∧
    (fun j => gain (m j) ((N j)^(-a))) =o[atTop] (fun j => log (m j:ℝ)) := by
  have hw := width_linear h
  have hsmall : Tendsto (fun j => (N j)^(1-a)) atTop (𝓝 0) := by
    rw [show 1-a = -(a-1) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp h.1
  have harg : Tendsto (fun j => (N j)^(-a)*width (m j)/2) atTop (𝓝 0) := by
    have hu := hsmall.const_mul (D/2)
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hw] with j hj
      exact div_nonneg (mul_nonneg (rpow_nonneg hj.2.1.le _) hj.2.2.1.le) (by norm_num)
    · filter_upwards [hw] with j hj
      have hn := hj.2.1
      have hd := mul_le_mul_of_nonneg_left hj.2.2.2.2 (rpow_nonneg hn.le (-a))
      change (N j)^(-a)*width (m j)/2 ≤ D/2*(N j)^(1-a)
      rw [sub_eq_add_neg,rpow_add hn,rpow_one]
      linarith only [hd]
  have hgain : (fun j => gain (m j) ((N j)^(-a))) =O[atTop] (fun j => (N j)^(2-a)) := by
    refine IsBigO.of_bound (D^2/8) ?_
    filter_upwards [hw] with j hj
    have hn := hj.2.1
    obtain ⟨hl,hu⟩ := gain_bounds (m j) (rpow_pos_of_pos hn (-a))
    have hsq := pow_le_pow_left₀ hj.2.2.1.le hj.2.2.2.2 2
    have hd := mul_le_mul_of_nonneg_left hsq (rpow_nonneg hn.le (-a))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl,abs_of_nonneg (rpow_nonneg hn.le _)]
    rw [sub_eq_add_neg,rpow_add hn,rpow_two]
    linarith only [hu,hd]
  have hpow : (fun j => (N j)^(2-a)) =o[atTop] N := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · refine hsmall.congr' ?_
      filter_upwards [hw] with j hj
      rw [show 2-a = 1-a+1 by ring,rpow_add hj.2.1,rpow_one,mul_div_cancel_right₀ _ hj.2.1.ne']
    · filter_upwards [hw] with j hj hn
      exact (hj.2.1.ne' hn).elim
  have hN : N =O[atTop] (fun j => log (m j:ℝ)) := by
    refine IsBigO.of_bound (1/c) ?_
    filter_upwards [hw,h.2.2.2] with j hj hj'
    have hc := h.2.1
    have hl := (mul_pos hc hj.2.1).trans_le hj'.1
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hj.2.1,abs_of_pos hl,one_div,
      inv_mul_eq_div,le_div_iff₀ hc,mul_comm]
    exact hj'.1
  have hlast := hpow.trans_isBigO hN
  exact ⟨harg,hgain,hlast,hgain.trans_isLittleO hlast⟩

/-- At s = 2/log(M−1) the cost is uniformly bounded and the half-mass
example gains exactly κ log(M−1)/2. -/
theorem selected_order {N : ℕ → ℝ} {m : ℕ → ℕ} {c D : ℝ}
    (h : linearSize N m c D) (b : ℝ) :
    ∀ᶠ j in atTop, let s := 2 / width (m j)
                   0 < s ∧ s*width (m j)/2 = 1 ∧
                   s*b^2*N j/8 = b^2*N j/(4*width (m j)) ∧
                   b^2*N j/(4*width (m j)) ≤ b^2/(2*c) ∧
                   gain (m j) s = kappa * width (m j) / 2 := by
  filter_upwards [width_linear h] with j hj
  let s := 2 / width (m j)
  have hc := h.2.1
  have hw := hj.2.2.1
  have hs : 0 < s := div_pos (by norm_num) hw
  let i : Fin (m j) := ⟨0,by have := hj.1; omega⟩
  obtain ⟨hg,hg'⟩ := half_example hj.1 i hs
  refine ⟨hs,?_,?_,?_,hg.symm.trans hg'⟩
  · rw [div_mul_cancel₀ _ hw.ne']
    norm_num
  · ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hj.2.2.2.1 (sq_nonneg b)]

/-- The negative term of (87) is uniformly of order log(M−1) on
every interval [δ,1−δ] with δ > 0. -/
theorem interior_gain (hM : 3 ≤ M) {δ : ℝ} (hδ : 0 < δ)
    {p : Fin M → ℝ} (hp : IsPMF p) (ht : θ p ∈ Set.Icc δ (1-δ)) :
    0 < kappa*δ^2 ∧
    kappa*δ^2*width M ≤ kappa*θ p*(1-θ p)*width M ∧
    renyi (orderM M) p ≤ θ p*width M - kappa*δ^2*width M + cZero := by
  have hprod := mul_le_mul ht.1 (show δ ≤ 1 - θ p by linarith only [ht.2]) hδ.le
    (hδ.le.trans ht.1)
  have hterm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod kappa_pos.le)
    (width_sandwich hM).1.le
  rw [← mul_assoc kappa (θ p),← sq] at hterm
  exact ⟨mul_pos kappa_pos (pow_pos hδ _),hterm,
    (pointwiseRenyi_proof M hM _ hp).trans (by linarith only [hterm])⟩


/-- At zero MAP error both maxima vanish. -/
theorem zero_error (hM : 2 ≤ M) (i : Fin M) {α : ℝ} (hα : 1 < α) :
    θ (flat i 0) = 0 ∧ entropy (flat i 0) = 0 ∧ renyi α (flat i 0) = 0 := by
  have hm : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have ht := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hm)).mpr hm.le)
  obtain ⟨_,hz,he⟩ := flat_valid hM i (t := 0) ⟨le_rfl,ht⟩
  refine ⟨hz,by simpa using he,?_⟩
  rw [renyi,flat_sum i 0 (fun x => x^α)]
  simp [zero_rpow (zero_lt_one.trans hα).ne']

/-- The largest admissible MAP error is strictly less than one at finite M,
but tends to one along uniform posteriors. The entropy gap there is zero. -/
theorem uniform_endpoint (hM : 0 < M) {α : ℝ} (hα : 1 < α) :
    θ (uniformPMF (Fin M)) = 1 - 1/(M:ℝ) ∧
    θ (uniformPMF (Fin M)) < 1 ∧
    entropy (uniformPMF (Fin M)) = renyi α (uniformPMF (Fin M)) := by
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  refine ⟨?_,(map_error_range uniformPMF_isPMF).2,?_⟩
  · unfold θ
    congr 1
    apply IsGreatest.csSup_eq
    refine ⟨⟨⟨0,hM⟩,by simp [uniformPMF]⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    simp [uniformPMF]
  · rw [entropy_uniformPMF,Fintype.card_fin,renyi_uniform hM hα]

theorem near_one :
    Tendsto (fun n : ℕ => θ (uniformPMF (Fin n))) atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (uniform_endpoint hn (show (1:ℝ) < 2 by norm_num)).1.symm

/-- A code within O(log N) of the Fano upper bound satisfies the linear
message-size scaling assumed in the two order comparisons. -/
theorem near_capacity_size {W : X → Y → ℝ} (hw : dmc W) (hc : 0 < capacity W)
    {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) 1) {s : Family X Y}
    (hd : ∀ j, valid W (s.code j) (s.N j) e) (hn : Tendsto s.N atTop atTop)
    (hgap : (fun j => log (s.M j:ℝ) - (s.N j * capacity W + binEntropy e)/(1-e))
      =O[atTop] (fun j => log (s.N j))) :
    firstOrder W e s ∧ ∃ c D, linearSize s.N s.M c D := by
  let R := capacity W / (1-e)
  have hden := sub_pos.mpr he.2
  have hr : 0 < R := div_pos hc hden
  have hsmall := hgap.trans_isLittleO (isLittleO_log_id_atTop.comp_tendsto hn)
  have hh := (hsmall.tendsto_div_nhds_zero.add
    ((tendsto_const_nhds (x := binEntropy e/(1-e))).div_atTop hn)).add
      (tendsto_const_nhds (x := R))
  rw [zero_add,zero_add] at hh
  have hrate : Tendsto (fun j => log (s.M j:ℝ) / s.N j) atTop (𝓝 R) := by
    refine hh.congr' ?_
    filter_upwards with j
    change (log (s.M j:ℝ) - (s.N j*capacity W + binEntropy e)/(1-e))/s.N j +
      binEntropy e/(1-e)/s.N j + capacity W/(1-e) = _
    have hpos := (hd j).1
    field_simp
    ring
  refine ⟨⟨hw,hc,he,hd,hn,hrate⟩,R/2,R+1,hn,half_pos hr,by positivity,?_⟩
  filter_upwards [hrate.eventually (lt_mem_nhds (half_lt_self hr)),
    hrate.eventually (gt_mem_nhds (lt_add_one R))] with j hl hu
  exact ⟨((lt_div_iff₀ (hd j).1).mp hl).le, ((div_lt_iff₀ (hd j).1).mp hu).le⟩

def middle (W : X → Y → ℝ) (d : Code X Y M) (δ : ℝ) :=
  prob W d (fun a => risk W d a ∈ Set.Icc δ (1-δ))

omit [Fintype X] in
theorem middle_probability {W : X → Y → ℝ} (hw : IsChannel W) {d : Code X Y M}
    (hd : regular W d) {δ : ℝ} (hδ : 0 < δ) :
    δ^2 * middle W d δ ≤ polarMoment W d := by
  unfold middle prob polarMoment
  rw [← terminal_avg_mul_left]
  apply terminal_avg_mono hw hd
    (terminal_integrable_mul_left _ (terminal_integrable_flag hw hd _)) (polar_integrable hw hd)
  intro a
  by_cases h : risk W d a ∈ Set.Icc δ (1-δ)
  · rw [flag,ite_eq_left h,mul_one,sq]
    exact mul_le_mul h.1 (by linarith only [h.2]) hδ.le (hδ.le.trans h.1)
  · rw [flag,ite_eq_right h,mul_zero]
    have hz := risk_mem_Icc hw hd a
    exact mul_nonneg hz.1 (sub_nonneg.mpr hz.2)

/-- Concentration at the two endpoints, without any common-support hypothesis. -/
theorem endpoint_concentration {W : X → Y → ℝ} (hsib : sibsonInput W) {e : ℝ}
    {s : Family X Y} (h : firstOrder W e s) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun j => middle W (s.code j) δ) atTop (𝓝 0) := by
  have hu := (firstOrder_polar_tendsto hsib h).div_const (δ^2)
  rw [zero_div] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards with j
    exact terminal_avg_nonneg h.1.2.2 (h.2.2.2.1 j).2.2.1 fun _ => flag_nonneg _
  · filter_upwards with j
    rw [le_div_iff₀ (sq_pos_of_pos hδ),mul_comm]
    exact middle_probability h.1.2.2 (h.2.2.2.1 j).2.2.1 hδ


/-- Combining the chosen increment with the Sibson estimate gives a channel-dependent
constant, uniform over the indicated tail of the code sequence. -/
theorem selected_cost {W : X → Y → ℝ} (hsib : sibsonInput W) (hw : dmc W)
    {p : X → ℝ} (hp : optimal W p) {N : ℕ → ℝ} {m : ℕ → ℕ} {c D : ℝ}
    (h : linearSize N m c D) :
    ∀ᶠ j in atTop,
      N j * (sibsonCapacity W (orderM (m j)) - capacity W) ≤
        (bCh W p)^2 * N j / (4 * width (m j)) ∧
      (bCh W p)^2 * N j / (4 * width (m j)) ≤ (bCh W p)^2 / (2*c) := by
  filter_upwards [selected_order h (bCh W p),width_linear h] with j hj hwj
  obtain ⟨hs,_,he,hu,_⟩ := hj
  have hc := sibsonExcess_proof W hsib hw p hp _ hs
  refine ⟨?_,hu⟩
  unfold orderM
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hc hwj.2.1.le]

end VLF.OrderComparison
