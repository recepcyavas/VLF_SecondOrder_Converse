module

public import VLFProof.CodeProofs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public noncomputable section
open InfoTheory MeasureTheory
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype Y] {M : ℕ}

private abbrev TerminalHistory (Y : Type) := Σ n : ℕ, Fin 3 × Hist Y n

private def atomOf (h : TerminalHistory Y) (m : Fin M) : Atom Y M 3 :=
  ⟨h.1, (h.2.1,m), h.2.2⟩

private def reassociate : TerminalHistory Y × Fin M ≃ Atom Y M 3 where
  toFun v := atomOf v.1 v.2
  invFun a := (⟨a.1,a.2.1.1,a.2.2⟩,msg a)
  left_inv := by rintro ⟨⟨n,u,y⟩,m⟩; rfl
  right_inv := by rintro ⟨n,⟨u,m⟩,y⟩; rfl

private theorem padded_history_injective {Y : Type} [Fintype Y] {M : ℕ} (m : Fin M) :
    Function.Injective (fun h : TerminalHistory Y => padded (atomOf h m)) := by
  rintro ⟨n,u,y⟩ ⟨k,v,z⟩ h
  have hu : u = v := congrArg Prod.fst h
  have hn : n = k := by
    rcases lt_trichotomy n k with hlt | he | hlt
    · have heq : (padded (atomOf ⟨n,u,y⟩ m)).2 n = (padded (atomOf ⟨k,v,z⟩ m)).2 n :=
        congrFun (congrArg Prod.snd h) n
      simp [padded,atomOf,hlt] at heq
    · exact he
    · have heq : (padded (atomOf ⟨n,u,y⟩ m)).2 k = (padded (atomOf ⟨k,v,z⟩ m)).2 k :=
        congrFun (congrArg Prod.snd h) k
      simp [padded,atomOf,hlt] at heq
  subst k
  subst v
  have hz : y = z := by
    funext i
    have heq := congrFun (congrArg Prod.snd h) i.val
    simpa [padded,atomOf,i.isLt] using heq
  subst z
  rfl

/-- Padded observations identify every statistic that depends only on the terminal history. -/
private theorem equal_on_padded_of_history {A : Type} {f : Atom Y M 3 → A}
    (hf : ∀ (t : TerminalHistory Y) (m m' : Fin M), f (atomOf t m) = f (atomOf t m'))
    {a b : Atom Y M 3} (h : padded a = padded b) : f a = f b := by
  obtain ⟨⟨t,m⟩,rfl⟩ := reassociate.surjective a
  obtain ⟨⟨t',m'⟩,rfl⟩ := reassociate.surjective b
  have hh : padded (atomOf t m) = padded (atomOf t' m) := h
  have hEq := padded_history_injective m hh
  subst t'
  exact hf t m m'

theorem terminal_eq_of_padded_eq (W : X → Y → ℝ) (d : Code X Y M)
    {a b : Atom Y M 3} (h : padded a = padded b) : terminal W d a = terminal W d b :=
  equal_on_padded_of_history (fun _ _ _ => rfl) h

theorem tau_eq_of_padded_eq {a b : Atom Y M 3} (h : padded a = padded b) : τ a = τ b :=
  equal_on_padded_of_history (fun _ _ _ => rfl) h

private theorem measurable_on_history {A : Type} [MeasurableSpace A]
    {f : Atom Y M 3 → A} (h : ∀ (t : TerminalHistory Y) (m m' : Fin M),
      f (atomOf t m) = f (atomOf t m')) :
    @Measurable _ _ (observed Y M 3) _ f := by
  classical
  let : MeasurableSpace (Option Y) := ⊤
  let : MeasurableSingletonClass (Option Y) := ⟨fun _ => trivial⟩
  intro B _
  apply MeasurableSpace.measurableSet_comap.mpr
  let D := padded '' (f ⁻¹' B)
  refine ⟨D, ((Set.to_countable (f ⁻¹' B)).image padded).measurableSet, ?_⟩
  ext a
  constructor
  · rintro ⟨a', ha', hp⟩
    obtain ⟨⟨t,m⟩,rfl⟩ := reassociate.surjective a
    obtain ⟨⟨t',m'⟩,rfl⟩ := reassociate.surjective a'
    have hp' : padded (atomOf t' m) = padded (atomOf t m) := hp
    have he := padded_history_injective m hp'
    subst t'
    change f (atomOf t m) ∈ B
    rw [h t m m']
    exact ha'
  · intro ha
    exact ⟨a,ha,rfl⟩

theorem paddedPosterior_proof [MeasurableSpace Y] (W : X → Y → ℝ) : paddedPosterior W := by
  intro _ hw M d hd
  refine ⟨measurable_on_history (fun _ _ _ => rfl),
    measurable_on_history (fun _ _ _ => rfl), fun m =>
      ⟨measurable_on_history (fun _ _ _ => rfl), ?_⟩⟩
  intro B hB
  obtain ⟨D,_,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let F := fun a : Atom Y M 3 => mass W d a * flag (msg a = m ∧ padded a ∈ D)
  let G := fun a : Atom Y M 3 => mass W d a * (terminal W d a m * flag (padded a ∈ D))
  have hF : Summable F := integrable_of_bounded hw.2.2 hd (K := 1) (fun a => by
    by_cases ha : msg a = m ∧ padded a ∈ D <;> simp [flag,ha])
  have hG : Summable G := integrable_of_bounded hw.2.2 hd (K := 1) (fun a => by
    have hp := rho_isPMF hw.2.2 hd (τ a) (seedAt a) a.2.2
    by_cases ha : padded a ∈ D
    · have hnonneg : 0 ≤ terminal W d a m := hp.nonneg m
      simpa only [flag, ite_eq_left ha, mul_one, abs_of_nonneg hnonneg] using
        (show terminal W d a m ≤ 1 from hp.le_one m)
    · simp [flag,ha])
  change (∑' a, F a) = ∑' a, G a
  rw [← reassociate.tsum_eq F, ← reassociate.tsum_eq G]
  have hFs : Summable (fun c : TerminalHistory Y × Fin M => F (reassociate c)) :=
    reassociate.summable_iff.mpr hF
  have hGs : Summable (fun c : TerminalHistory Y × Fin M => G (reassociate c)) :=
    reassociate.summable_iff.mpr hG
  rw [hFs.tsum_prod,hGs.tsum_prod]
  refine tsum_congr fun t => ?_
  rw [tsum_fintype,tsum_fintype]
  let a := atomOf t m
  change (∑ j, mass W d (atomOf t j) * flag (j = m ∧ padded a ∈ D)) =
    ∑ j, mass W d (atomOf t j) * (terminal W d a m * flag (padded a ∈ D))
  by_cases ha : padded a ∈ D
  · simp only [ha,and_true,flag,ite_true,mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ]
    rw [← Finset.sum_mul, mul_comm]
    exact terminal_fiber_bayes hw.2.2 hd t.1 t.2.1 t.2.2 m
  · simp [ha,flag]


theorem weighted_decoding_error {W : X → Y → ℝ} (hW : IsChannel W)
    {d : Code X Y M} (hd : regular W d) (g : ∀ n, Fin 3 → Hist Y n → Fin M)
    {f : Atom Y M 3 → ℝ} (hf : integrable W d f)
    (hobs : ∀ a b, padded a = padded b → f a = f b) :
    avg W d (fun a => f a * flag (g a.1 (seedAt a) a.2.2 ≠ msg a)) =
      avg W d (fun a => f a * (1 - terminal W d a (g a.1 (seedAt a) a.2.2))) := by
  let F := fun a : Atom Y M 3 => mass W d a * (f a * flag (g a.1 (seedAt a) a.2.2 ≠ msg a))
  let G := fun a : Atom Y M 3 => mass W d a * (f a * (1 - terminal W d a (g a.1 (seedAt a) a.2.2)))
  have habs : Summable (fun a => |mass W d a * f a|) := hf.abs
  have hF : Summable F := by
    apply Summable.of_norm_bounded habs
    intro a
    by_cases ha : g a.1 (seedAt a) a.2.2 = msg a <;>
      simp [F,flag,ha,Real.norm_eq_abs]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hG : Summable G := by
    apply Summable.of_norm_bounded habs
    intro a
    let p := terminal W d a (g a.1 (seedAt a) a.2.2)
    have hp := rho_isPMF hW hd a.1 (seedAt a) a.2.2
    have h0 : 0 ≤ p := hp.nonneg _
    have h1 : p ≤ 1 := hp.le_one _
    change |mass W d a * (f a * (1-p))| ≤ |mass W d a * f a|
    rw [← mul_assoc, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  change (∑' a, F a) = ∑' a, G a
  rw [← reassociate.tsum_eq F, ← reassociate.tsum_eq G]
  have hFs : Summable (fun c : TerminalHistory Y × Fin M => F (reassociate c)) :=
    reassociate.summable_iff.mpr hF
  have hGs : Summable (fun c : TerminalHistory Y × Fin M => G (reassociate c)) :=
    reassociate.summable_iff.mpr hG
  rw [hFs.tsum_prod,hGs.tsum_prod]
  refine tsum_congr fun t => ?_
  rw [tsum_fintype,tsum_fintype]
  let m := g t.1 t.2.1 t.2.2
  let a := atomOf t m
  change (∑ j, mass W d (atomOf t j) * (f (atomOf t j) * flag (m ≠ j))) =
    ∑ j, mass W d (atomOf t j) * (f (atomOf t j) * (1 - terminal W d a m))
  have hsame : ∀ j, f (atomOf t j) = f a := fun j => hobs _ _ rfl
  simp_rw [hsame]
  have hflags : ∀ j : Fin M, flag (m ≠ j) = 1 - flag (m = j) := by
    intro j
    by_cases he : m = j <;> simp [flag,he]
  simp_rw [hflags,mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul]
  have hsingle : ∑ j, mass W d (atomOf t j) * (f a * flag (m = j)) = mass W d a * f a := by
    simp only [flag,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,a]
  have hfiber : mass W d a = terminal W d a m * ∑ j, mass W d (atomOf t j) :=
    terminal_fiber_bayes hW hd t.1 t.2.1 t.2.2 m
  rw [hsingle,hfiber]
  ring

theorem mapOptimality_proof (W : X → Y → ℝ) : mapOptimality W := by
  intro hw M d hd
  have hleast : ∀ n u y, let p := rho W d n u y
      IsLeast {m | p m = peak p} ((mapCode W d).dec n u y) :=
    fun n u y => isLeast_chooseMAP (p := rho W d n u y) (d.dec n u y)
  have havg : ∀ f : Atom Y M 3 → ℝ, (∀ a b, padded a = padded b → f a = f b) →
      integrable W d f → onEvent W d (wrong W d) f = avg W d (fun a => f a * risk W d a) := by
    intro f hobs hf
    have he := weighted_decoding_error hw.2.2 hd (mapCode W d).dec hf hobs
    unfold onEvent
    convert he using 2
    · rfl
    · funext a
      have hm := (hleast a.1 (seedAt a) a.2.2).1
      change terminal W d a ((mapCode W d).dec a.1 (seedAt a) a.2.2) = peak (terminal W d a) at hm
      unfold risk θ
      rw [← hm]
  have hconst : integrable W d (fun _ => 1) := integrable_of_bounded hw.2.2 hd (K := 1) (by simp)
  have hprob : prob W d (wrong W d) = avg W d (risk W d) := by
    simpa [onEvent,prob] using havg (fun _ => 1) (fun _ _ _ => rfl) hconst
  refine ⟨fun n u y => ⟨rho_isPMF hw.2.2 hd n u y,hleast n u y⟩,
    (map_regular_and_mean W d hd).1, rfl, rfl, hprob, ?_, havg⟩
  have herr : error W d = avg W d (fun a => 1 - terminal W d a (estimate d a)) := by
    simpa [error,prob,estimate,avg] using
      weighted_decoding_error hw.2.2 hd d.dec hconst (fun _ _ _ => rfl)
  rw [herr]
  have hp (a : Atom Y M 3) : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hd a.1 (seedAt a) a.2.2
  have hb (a : Atom Y M 3) : terminal W d a (estimate d a) ≤ peak (terminal W d a) :=
    le_csSup (Set.finite_range _).bddAbove ⟨estimate d a,rfl⟩
  have hpeak (a : Atom Y M 3) :
      peak (terminal W d a) = terminal W d a ((mapCode W d).dec a.1 (seedAt a) a.2.2) :=
    (hleast a.1 (seedAt a) a.2.2).1.symm
  have hbound (a : Atom Y M 3) (m : Fin M) : |1 - terminal W d a m| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((hp a).le_one m))]
    linarith [(hp a).nonneg m]
  apply Summable.tsum_le_tsum
  · intro a
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hb a) _) (mass_nonneg hw.2.2 hd a)
  · exact integrable_of_bounded hw.2.2 hd (K := 1) (fun a => by
      unfold risk θ
      rw [hpeak]
      exact hbound _ _)
  · exact integrable_of_bounded hw.2.2 hd (K := 1) (fun a => hbound _ _)

end VLF
