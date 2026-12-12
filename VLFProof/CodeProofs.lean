module

public import VLFProof.Observation

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype Y] {M S : ℕ}

theorem prior_isPMF {X Y : Type} [Fintype Y] {M S : ℕ}
    {d : Scheme X Y M S} (hM : 0 < M) (hseed : IsPMF d.seed) :
    IsPMF (prior d) := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact hseed.prodDist uniformPMF_isPMF

theorem mass_nonneg {W : X → Y → ℝ} (hW : IsChannel W) {d : Scheme X Y M S}
    (hd : regular W d) (a : Atom Y M S) : 0 ≤ mass W d a := by
  unfold mass
  split
  · exact (fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hW a.1).nonneg _
  · exact le_rfl

theorem observation_isChannel {W : X → Y → ℝ} (hW : IsChannel W)
    {d : Scheme X Y M S} (hseed : IsPMF d.seed) (n : ℕ) :
    IsChannel (observation W d n) :=
  fun _ => fbLaw_isPMF hseed hW n

theorem rho_isPMF {W : X → Y → ℝ} (hW : IsChannel W) {d : Scheme X Y M S}
    (hd : regular W d) (n : ℕ) (u : Fin S) (y : Hist Y n) : IsPMF (rho W d n u y) := by
  let : Nonempty (Fin M) := ⟨⟨0, hd.1⟩⟩
  exact posterior_isChannel uniformPMF_isPMF (observation_isChannel hW hd.2.1 n) (u,y)

theorem observation_snoc {X Y : Type} [Fintype Y] {M S : ℕ}
    (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ)
    (u : Fin S) (m : Fin M) (y : Hist Y n) (z : Y) :
    observation W d (n+1) m (u,Fin.snoc y z) =
      observation W d n m (u,y) * W (d.enc n (u,m) y) z :=
  fbLaw_snoc n u y z

theorem joint_law_factor {X Y : Type} [Fintype Y] {M S : ℕ}
    (W : X → Y → ℝ) (d : Scheme X Y M S) (n : ℕ)
    (u : Fin S) (m : Fin M) (y : Hist Y n) :
    fbLaw (prior d) W d.enc n ((u,m),y) =
      uniformPMF (Fin M) m * observation W d n m (u,y) := by
  induction n with
  | zero => simp [prior, prodDist, observation, fbLaw, mul_comm]
  | succ n ih =>
      simp only [observation, fbLaw] at ih ⊢
      rw [ih]
      ring

theorem integrable_of_bounded {W : X → Y → ℝ} (hW : IsChannel W)
    {d : Scheme X Y M S} (hd : regular W d) {f : Atom Y M S → ℝ} {K : ℝ}
    (hf : ∀ a, |f a| ≤ K) : integrable W d f := by
  apply Summable.of_norm_bounded (g := fun a => mass W d a * K)
    (hd.2.2.1.summable.mul_right K)
  intro a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mass_nonneg hW hd a)]
  exact mul_le_mul_of_nonneg_left (hf a) (mass_nonneg hW hd a)

theorem integrable_of_time_bound {W : X → Y → ℝ} (hW : IsChannel W)
    {d : Scheme X Y M S} (hd : regular W d) {f : Atom Y M S → ℝ} {K : ℝ}
    (hf : ∀ a, |f a| ≤ (τ a : ℝ) * K) : integrable W d f := by
  apply Summable.of_norm_bounded (g := fun a => (mass W d a * (τ a : ℝ)) * K)
    (hd.2.2.2.mul_right K)
  intro a
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mass_nonneg hW hd a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf a) (mass_nonneg hW hd a)

theorem isLeast_chooseMAP {p : Fin M → ℝ} (fallback : Fin M) :
    IsLeast {m | p m = peak p} (chooseMAP p fallback) := by
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ p
    (show (Finset.univ : Finset (Fin M)).Nonempty from ⟨fallback, Finset.mem_univ _⟩)
  have hs : IsGreatest (Set.range p) (p m) :=
    ⟨⟨m,rfl⟩, by
      intro a ha
      obtain ⟨j,hj⟩ := ha
      exact hj ▸ hm j (Finset.mem_univ _)⟩
  have hpeak : peak p = p m := hs.csSup_eq
  let T := Finset.univ.filter (fun j => p j = peak p)
  have hn : T.Nonempty := ⟨m, by simp [T,hpeak]⟩
  change IsLeast _ (if h : T.Nonempty then T.min' h else fallback)
  rw [dite_eq_left hn]
  refine ⟨?_, fun j hj => T.min'_le j (by simpa [T] using hj)⟩
  simpa [T] using T.min'_mem hn

theorem map_regular_and_mean {X Y : Type} [Fintype Y] {M S : ℕ} (W : X → Y → ℝ) (d : Scheme X Y M S)
    (hd : regular W d) :
    regular W (mapCode W d) ∧ mean W (mapCode W d) = mean W d := ⟨hd,rfl⟩

theorem historyRepresentation_proof {Y : Type} [Fintype Y]
    [MeasurableSpace Y] : historyRepresentation (Y := Y) := by
  intro _ Ω U Yout T hT
  choose B _ hB using fun n => MeasurableSpace.measurableSet_comap.mp (hT n)
  exact ⟨fun n u y => (u,y) ∈ B n, fun w n => by
    exact (Set.ext_iff.mp (hB n) w).symm⟩

theorem terminal_fiber_bayes {W : X → Y → ℝ} (hW : IsChannel W)
    {d : Scheme X Y M S} (hd : regular W d) (n : ℕ) (u : Fin S) (y : Hist Y n) (m : Fin M) :
    mass W d ⟨n, (u,m), y⟩ =
      rho W d n u y m * ∑ j : Fin M, mass W d ⟨n, (u,j), y⟩ := by
  let p := uniformPMF (Fin M)
  let obs := observation W d n
  let q := outDist p obs (u,y)
  change (if first d n u y then fbLaw (prior d) W d.enc n ((u,m),y) else 0) =
    rho W d n u y m * ∑ j : Fin M,
      (if first d n u y then fbLaw (prior d) W d.enc n ((u,j),y) else 0)
  by_cases hf : first d n u y
  · simp only [ite_eq_left hf, joint_law_factor]
    change p m * obs m (u,y) = posterior p obs (u,y) m * q
    by_cases hq : q = 0
    · let : Nonempty (Fin M) := ⟨⟨0,hd.1⟩⟩
      have hp : IsPMF p := uniformPMF_isPMF
      have hobs := observation_isChannel hW hd.2.1 n
      have hle : p m * obs m (u,y) ≤ q :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hp.nonneg j) ((hobs j).nonneg _))
          (Finset.mem_univ m)
      rw [hq, mul_zero]
      exact le_antisymm (hq ▸ hle) (mul_nonneg (hp.nonneg m) ((hobs m).nonneg _))
    · rw [posterior, ite_eq_right hq]
      exact (div_mul_cancel₀ _ hq).symm
  · simp [hf]

/-- An immediate decision on the only message is a valid code at any positive budget. -/
theorem oneMessage_admissible {X Y : Type} [Fintype Y] (W : X → Y → ℝ) (x : X) {N e : ℝ}
    (hN : 0 < N) (he : e ∈ Set.Icc (0 : ℝ) 1) : admissible W N 1 e := by
  let d : Code X Y 1 :=
    ⟨fun u => if u = 0 then 1 else 0, fun _ _ _ => x, fun _ _ _ => True, fun _ _ _ => 0⟩
  let a₀ : Atom Y 1 3 := ⟨0,(0,0), Fin.elim0⟩
  have hm₀ : mass W d a₀ = 1 := by
    norm_num [a₀,d,mass,first,seedAt,fbLaw,prior,prodDist,uniformPMF]
  have hm : ∀ a : Atom Y 1 3, a ≠ a₀ → mass W d a = 0 := by
    rintro ⟨n,⟨u,m⟩,y⟩ ha
    cases n with
    | zero =>
      have hm : m = 0 := Subsingleton.elim _ _
      subst m
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      subst y
      have hu : u ≠ 0 := fun h => ha (h ▸ rfl)
      simp [d,mass,prior,prodDist,fbLaw,seedAt,hu]
    | succ n =>
      have hfirst : ¬ first d (n+1) u y := by
        intro h
        exact h.2 ⟨0,Nat.zero_lt_succ _⟩ trivial
      exact ite_eq_right hfirst
  have hs : HasSum (mass W d) 1 := hm₀ ▸ hasSum_single a₀ hm
  have hlen : ∀ a : Atom Y 1 3, mass W d a * (τ a : ℝ) = 0 := by
    intro a
    by_cases eq : a = a₀
    · subst a
      simp [τ,a₀]
    · rw [hm _ eq,zero_mul]
  have hmean : mean W d = 0 := by simp [mean,avg,hlen]
  have herr : error W d = 0 := by
    unfold error prob avg
    simp [flag, show ∀ a : Atom Y 1 3, estimate d a = msg a from fun _ => Subsingleton.elim _ _]
  exact ⟨d,hN,he,⟨by decide,⟨by intro u; dsimp [d]; split <;> norm_num, by simp [d]⟩,
    hs, by simp [integrable,hlen]⟩, hmean ▸ hN.le, herr ▸ he.1⟩

end VLF
