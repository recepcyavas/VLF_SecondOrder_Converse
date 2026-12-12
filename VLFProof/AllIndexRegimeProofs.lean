module

public import VLFProof.OperationalRegimeProofs

/-! The operational optimizers with admissible codes at every index. -/
@[expose] public noncomputable section
open InfoTheory Real Filter
open scoped Topology Classical

namespace VLF.Operational
variable {X Y : Type} [Fintype X] [Fintype Y] {W : X → Y → ℝ}

def reliabilityEverywhere (W : X → Y → ℝ) (R : ℝ) (s : ℕ → Entry X Y) : Prop :=
  (∀ j, regular W (s j).code ∧ 0 < time W (s j) ∧ err W (s j) ∈ Set.Ioo (0:ℝ) 1) ∧
  Tendsto (fun j => err W (s j)) atTop (𝓝 0) ∧
  Tendsto (fun j => time W (s j)) atTop atTop ∧
  Tendsto (actualRate W s) atTop (𝓝 R)

def moderateEverywhere (W : X → Y → ℝ) (r : ℕ → ℝ) (s : ℕ → Entry X Y) : Prop :=
  (∀ n, 0 < n → regular W (s n).code ∧ time W (s n) ≤ n ∧
    err W (s n) ∈ Set.Ioo (0:ℝ) 1 ∧ capacity W - r n ≤ size (s n) / (n:ℝ)) ∧
  Tendsto (fun n => err W (s n)) atTop (𝓝 0)

def burnashevAll (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ R ∈ Set.Ioo (0:ℝ) (capacity W),
    optimal (reliabilityEverywhere W R) (reliabilityExponent W) (cOne W * (1-R/capacity W))

def moderateAll (W : X → Y → ℝ) : Prop :=
  mainChannel W → ∀ r, backoff r →
    optimal (moderateEverywhere W r) (moderateExponent W r) (cOne W / capacity W)

private theorem restrict_optimum {α : Type} {P Q : α → Prop} {f : α → ℕ → ℝ} {q : ℝ}
    (h : optimal P f q) (hle : ∀ s, Q s → P s)
    (hwit : ∃ s, Q s ∧ Tendsto (f s) atTop (𝓝 q)) : optimal Q f q := by
  refine ⟨⟨?_,?_⟩,fun s hs => h.2.1 s (hle s hs),hwit⟩
  · obtain ⟨s,hs,hlim⟩ := hwit
    exact ⟨s,hs,hlim.liminf_eq⟩
  · rintro a ⟨s,hs,heq⟩
    exact h.1.2 (show a ∈ {x | ∃ u, P u ∧ liminf (f u) atTop = x} from
      ⟨s,hle s hs,heq⟩)

/-- A single admissible tail entry suffices for the entire reliability prefix. -/
theorem burnashevAll_of_tail (h : burnashev W) : burnashevAll W := by
  intro hw R hR
  have ho := h hw R hR
  apply restrict_optimum ho
  · intro s hs
    exact ⟨Eventually.of_forall (fun j => ⟨(hs.1 j).1,(hs.1 j).2.2⟩),hs.2⟩
  obtain ⟨s,⟨hd,he,ht,hr⟩,hlim⟩ := ho.2.2
  let good := fun d : Entry X Y => regular W d.code ∧ 0 < time W d ∧ err W d ∈ Set.Ioo (0:ℝ) 1
  have hg : ∀ᶠ j in atTop, good (s j) := by
    filter_upwards [hd,ht.eventually (eventually_gt_atTop 0)] with j h₁ h₂
    exact ⟨h₁.1,h₂,h₁.2⟩
  obtain ⟨k,hk⟩ := hg.exists
  let u := fun j => if good (s j) then s j else s k
  have hsu : s =ᶠ[atTop] u := hg.mono fun _ hj => (ite_eq_left hj).symm
  refine ⟨u,⟨?_,he.congr' ?_,ht.congr' ?_,hr.congr' ?_⟩,hlim.congr' ?_⟩
  · intro j
    change good (u j)
    unfold u
    split
    · assumption
    · exact hk
  · exact hsu.mono fun _ hj => congrArg (err W) hj
  · exact hsu.mono fun _ hj => congrArg (time W) hj
  · filter_upwards [hsu] with j hj
    unfold actualRate
    rw [hj]
  · filter_upwards [hsu] with j hj
    simp only [reliabilityExponent,exponent,hj]

omit [Fintype X] in
/-- A fixed time-zero guess on any number of equiprobable messages. -/
theorem immediateGuess (hw : dmc W) {M : ℕ} (hM : 2 ≤ M) :
    ∃ d : Code X Y M, regular W d ∧ mean W d = 0 ∧ error W d = 1-1/(M:ℝ) := by
  obtain ⟨x⟩ := hw.1
  have hpos : 0 < M := by omega
  have hm : (0:ℝ) < M := by exact_mod_cast hpos
  let i : Fin M := ⟨0,hpos⟩
  let d : Code X Y M :=
    ⟨fun u => if u = 0 then 1 else 0, fun _ _ _ => x, fun _ _ _ => True, fun _ _ _ => i⟩
  let g : Fin M → Atom Y M 3 := fun m => ⟨0,(0,m),Fin.elim0⟩
  have hg : Function.Injective g := fun _ _ h => congrArg msg h
  have hm₀ (m : Fin M) : mass W d (g m) = 1/(M:ℝ) := by
    simp [g,d,mass,first,fbLaw,prior,prodDist,uniformPMF]
  have hzero (a : Atom Y M 3) (ha : a ∉ Finset.univ.image g) : mass W d a = 0 := by
    obtain ⟨n,⟨u,m⟩,y⟩ := a
    cases n with
    | zero =>
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      subst y
      have hu : u ≠ 0 := by
        intro h
        subst u
        exact ha (Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩)
      simp [d,mass,prior,prodDist,fbLaw,seedAt,hu]
    | succ n =>
      have hfirst : ¬ first d (n+1) u y := fun h => h.2 ⟨0,Nat.zero_lt_succ _⟩ trivial
      exact ite_eq_right hfirst
  have hseed : IsPMF d.seed := ⟨by intro u; dsimp [d]; split <;> norm_num,by simp [d]⟩
  have hsum : HasSum (mass W d) 1 := by
    apply (mass_summable_le_one hw (d := d) hpos hseed).1.hasSum_iff.mpr
    rw [tsum_eq_sum hzero,Finset.sum_image (fun _ _ _ _ h => hg h)]
    simp only [hm₀,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_one_div_cancel hm.ne'
  have hlen : ∀ a : Atom Y M 3, mass W d a * (τ a : ℝ) = 0 := by
    intro a
    by_cases ha : a ∈ Finset.univ.image g
    · obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp ha
      simp [τ,g]
    · rw [hzero _ ha,zero_mul]
  refine ⟨d,⟨hpos,hseed,hsum,by simp [integrable,hlen]⟩,by simp [mean,avg,hlen],?_⟩
  unfold error prob avg
  rw [tsum_eq_sum (s := Finset.univ.image g) (fun a ha => by rw [hzero a ha,zero_mul]),
    Finset.sum_image (fun _ _ _ _ h => hg h)]
  simp_rw [hm₀]
  change (∑ m, (1/(M:ℝ))*flag (i ≠ m)) = _
  have hflip (m : Fin M) : flag (i ≠ m) = 1-flag (i = m) := by
    by_cases h : i=m <;> simp [flag,h]
  have hs : (∑ m : Fin M, flag (i = m)) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [flag]
    · intro m _ h
      simp [flag,Ne.symm h]
    · simp
  simp_rw [hflip]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,hs]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp


/-- At a single finite budget the rate condition alone can be met by
increasing M. The resulting large error affects no tail limit. -/
private theorem fill_moderate (hw : dmc W) (r : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ d : Entry X Y, regular W d.code ∧ time W d ≤ n ∧
      err W d ∈ Set.Ioo (0:ℝ) 1 ∧ capacity W - r n ≤ size d / (n:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (exp ((capacity W - r n)*n)))
  obtain ⟨h1,he⟩ := max_lt_iff.mp hM
  have hM' : 2 ≤ M := by
    have h : 1 < M := by exact_mod_cast h1
    omega
  obtain ⟨d,hd,ht,hp⟩ := immediateGuess hw hM'
  have hm := zero_lt_one.trans h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨M,d⟩,hd,ht.trans_le hn'.le,?_,?_⟩
  · change error W d ∈ _
    rw [hp]
    exact ⟨sub_pos.mpr ((div_lt_one hm).mpr h1),sub_lt_self _ (one_div_pos.mpr hm)⟩
  · apply (le_div_iff₀ hn').mpr
    exact ((lt_log_iff_exp_lt hm).mpr he).le

/-- Fill any inadmissible positive index with a time-zero code. The
attaining tail already has strictly positive error since its normalized
exponent tends to C₁/C > 0. -/
theorem moderateAll_of_tail (h : moderate W) : moderateAll W := by
  intro hw r hr
  have ho := h hw r hr
  apply restrict_optimum ho
  · intro s hs
    refine ⟨?_,hs.2⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    obtain ⟨hd,ht,_,hsize⟩ := hs.1 n hn
    exact ⟨hd,ht,hsize⟩
  obtain ⟨s,⟨hd,he⟩,hlim⟩ := ho.2.2
  have hq : 0 < cOne W/capacity W :=
    div_pos (hw.2.1.trans (capacity_lt_cOne hw.1 hw.2.1 hw.2.2)) hw.2.1
  let good := fun n : ℕ => fun d : Entry X Y =>
    regular W d.code ∧ time W d ≤ n ∧ err W d ∈ Set.Ioo (0:ℝ) 1 ∧
    capacity W - r n ≤ size d / (n:ℝ)
  have hg : ∀ᶠ n in atTop, good n (s n) := by
    filter_upwards [hd,hlim.eventually (lt_mem_nhds hq),
      he.eventually (gt_mem_nhds zero_lt_one)] with n hdn hpos he'
    have he₀ : 0 ≤ err W (s n) := tsum_nonneg fun a =>
      mul_nonneg (mass_nonneg hw.1.2.2 hdn.1 a) (show 0 ≤ flag (estimate (s n).code a ≠ msg a) from
        by unfold flag; split <;> norm_num)
    have hne : err W (s n) ≠ 0 := by
      intro hzero
      simp [moderateExponent,exponent,hzero] at hpos
    exact ⟨hdn.1,hdn.2.1,⟨he₀.lt_of_ne hne.symm,he'⟩,hdn.2.2⟩
  have hf (n : ℕ) : ∃ d, 0 < n → good n d := by
    by_cases hn : 0 < n
    · obtain ⟨d,hgood⟩ := fill_moderate hw.1 r n hn
      exact ⟨d,fun _ => hgood⟩
    · exact ⟨s 0,fun h' => (hn h').elim⟩
  choose f hf' using hf
  let u := fun n => if good n (s n) then s n else f n
  have hsu : s =ᶠ[atTop] u := hg.mono fun _ hj => (ite_eq_left hj).symm
  refine ⟨u,⟨?_,he.congr' ?_⟩,hlim.congr' ?_⟩
  · intro n hn
    change good n (u n)
    unfold u
    split
    · assumption
    · exact hf' n hn
  · exact hsu.mono fun _ hj => congrArg (err W) hj
  · filter_upwards [hsu] with n hn
    unfold moderateExponent exponent
    rw [hn]

theorem burnashevAll_proof (W : X → Y → ℝ) (hEJS : ejsInput Y)
    (hsib : sibsonInput W) (hYT : Ach.yavasTanInput W) : burnashevAll W :=
  burnashevAll_of_tail (burnashev_proof W hEJS hsib hYT)

theorem moderateAll_proof (W : X → Y → ℝ) (hEJS : ejsInput Y)
    (hsib : sibsonInput W) (hYT : Ach.yavasTanInput W) : moderateAll W :=
  moderateAll_of_tail (moderate_proof W hEJS hsib hYT)

theorem truongTanAll_proof (W : X → Y → ℝ) (hEJS : ejsInput Y)
    (hsib : sibsonInput W) (hYT : Ach.yavasTanInput W) (hw : mainChannel W)
    (r : ℕ → ℝ) (hp : ∀ n, 0 < n → 0 < r n) (h0 : Tendsto r atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => √(n:ℝ)*r n) atTop atTop) :
    optimal (moderateEverywhere W r) (moderateExponent W r) (cOne W / capacity W) :=
  moderateAll_proof W hEJS hsib hYT hw r (backoff_of_sqrt hp h0 hs)

end VLF.Operational
