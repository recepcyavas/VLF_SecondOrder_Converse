module

public import VLFProof.SeedMixtureProofs
public import VLFProof.Achievability
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF.Ach

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem reduceSeeds_proof {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (W : X → Y → ℝ) : reduceSeeds W := by
  intro hw M S d hd
  have hdmc : dmc W := ⟨inferInstance,inferInstance,hw⟩
  let T := Finset.univ.filter fun u : Fin S => 0 < d.seed u
  let A : Set (ℝ × ℝ) := {v | ∃ u, 0 < d.seed u ∧ seedPerformance W d u = v}
  have hweight : ∑ u ∈ T, d.seed u = 1 := by
    have h := Finset.sum_subset (Finset.filter_subset (fun u => 0 < d.seed u) Finset.univ)
      (f := d.seed) (fun j _ hj => le_antisymm (le_of_not_gt (fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hd.2.1.nonneg j))
    exact h.trans hd.2.1.sum_eq_one
  have hxy : (mean W d,error W d) ∈ convexHull ℝ A := by
    have h := (convex_convexHull ℝ A).sum_mem (t := T) (w := d.seed)
      (fun u _ => hd.2.1.nonneg u) hweight
      (fun u hu => subset_convexHull ℝ A
        (show seedPerformance W d u ∈ A from ⟨u,(Finset.mem_filter.mp hu).2,rfl⟩))
    have heq : ∑ u ∈ T, d.seed u • seedPerformance W d u =
        ∑ u, d.seed u • seedPerformance W d u := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have hz := le_antisymm (le_of_not_gt (fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hd.2.1.nonneg j)
      rw [hz,zero_smul]
    rwa [heq,← performance_eq_seed_sum hw hd] at h
  obtain ⟨ι,hi,z,w,hz,hind,hwpos,hwsum,hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hxy
  let : Fintype ι := hi
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  have hcard : Fintype.card ι ≤ 3 := by
    have := hind.card_le_finrank_succ
    have hh := (vectorSpan ℝ (Set.range z)).finrank_le
    omega
  have hsel (i : ι) : ∃ u, 0 < d.seed u ∧ seedPerformance W d u = z i :=
    hz ⟨i,rfl⟩
  choose u hupos hstats using hsel
  obtain ⟨u₀,hu₀⟩ : ∃ j, 0 < d.seed j := by
    by_contra! h
    have hz' : ∀ j : Fin S, d.seed j = 0 := fun j => le_antisymm (h j) (hd.2.1.nonneg j)
    simpa [hz'] using hd.2.1.sum_eq_one
  let E : ι ↪ Fin 3 := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  let q : Fin 3 → ℝ := Function.extend E w 0
  let f : Fin 3 → Fin S := Function.extend E u (fun _ => u₀)
  have hq : IsPMF q := by
    refine ⟨?_,?_⟩
    · intro j
      by_cases h : ∃ i, E i = j
      · obtain ⟨i,rfl⟩ := h
        simpa [q,E.injective.extend_apply] using (hwpos i).le
      · change 0 ≤ Function.extend E w 0 j
        rw [Function.extend_apply' (f := E) w (0 : Fin 3 → ℝ) j h]
        exact le_rfl
    · change ∑ j, Function.extend E w 0 j = 1
      rw [Finset.sum_extend_zero_of_injective _ E.injective,hwsum]
      exact fun i => Finset.mem_univ _
  have hf (j : Fin 3) (hj : 0 < q j) : 0 < d.seed (f j) := by
    by_cases h : ∃ i, E i = j
    · obtain ⟨i,rfl⟩ := h
      simpa [f,E.injective.extend_apply] using hupos i
    · change 0 < Function.extend E w 0 j at hj
      rw [Function.extend_apply' (f := E) w (0 : Fin 3 → ℝ) j h] at hj
      exact False.elim (lt_irrefl _ hj)
  let d' := reseed d f q
  have hd' : regular W d' := reseed_regular hdmc hd f hq hf
  have hxy' : (mean W d',error W d') = (mean W d,error W d) := by
    rw [performance_eq_seed_sum hw hd']
    change (∑ j, q j • seedPerformance W (reseed d f q) j) = _
    simp_rw [seedPerformance_reseed]
    let v := fun i => w i • z i
    have hv (j : Fin 3) : q j • seedPerformance W d (f j) = Function.extend E v 0 j := by
      by_cases h : ∃ i, E i = j
      · obtain ⟨i,rfl⟩ := h
        simp [q,f,v,E.injective.extend_apply,hstats]
      · change Function.extend E w 0 j • seedPerformance W d (f j) = Function.extend E v 0 j
        rw [Function.extend_apply' (f := E) w (0 : Fin 3 → ℝ) j h,Function.extend_apply' (f := E) v (0 : Fin 3 → ℝ × ℝ) j h]
        simp
    simp_rw [hv]
    rw [Finset.sum_extend_zero_of_injective _ E.injective]
    · exact hcomb
    · exact fun i => Finset.mem_univ _
  exact ⟨d',hd',congrArg Prod.fst hxy',congrArg Prod.snd hxy'⟩

end VLF.Ach
