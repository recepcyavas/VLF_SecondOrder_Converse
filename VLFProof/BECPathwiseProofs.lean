module

public import VLFProof.BECPrefixProofs
public import VLFProof.BECCounterfactualProofs

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF.BEC

private theorem total_one : total 1 = 0 := by
  norm_num [total,ell,k,Nat.log_eq_zero_iff]

private theorem slope_strict {m s : ℕ} (hm : 2 ≤ m) (hms : m < s) :
    total m/((m : ℝ)-1) < total s/((s : ℝ)-1) := by
  have h := strictMono_nat_of_lt_succ (f := fun n => total (n+2)/(((n+2 : ℕ) : ℝ)-1))
    (fun n => by
      have h := (pathIncrement_proof (n+2) (by omega)).2
      have he : ((n+1+2 : ℕ) : ℝ)-1 = ((n+2 : ℕ) : ℝ) := by push_cast; ring
      rw [he]
      exact sub_pos.mp (by simpa only [Nat.add_right_comm n 1 2] using h))
  have hm' : m-2+2 = m := Nat.sub_add_cancel hm
  have hs' : s-2+2 = s := Nat.sub_add_cancel (by omega)
  simpa only [hm',hs'] using h (show m-2 < s-2 by omega)

private theorem small_tree_bound {m s : ℕ} (hm : 1 ≤ m) (hs : 2 ≤ s) (hms : m ≤ s) :
    total m ≤ ((m : ℝ)-1)*(total s/((s : ℝ)-1)) ∧
      (1 < m → m < s → total m < ((m : ℝ)-1)*(total s/((s : ℝ)-1))) := by
  have hs' : 0 < (s : ℝ)-1 := by
    have h : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hlt (h1 : 1 < m) (h2 : m < s) :
      total m < ((m : ℝ)-1)*(total s/((s : ℝ)-1)) := by
    have h : 0 < (m : ℝ)-1 := by
      have h' : (1 : ℝ) < m := by exact_mod_cast h1
      linarith
    simpa only [mul_comm ((m : ℝ)-1)] using
      (div_lt_iff₀ h).mp (slope_strict (by omega) h2)
  refine ⟨?_,hlt⟩
  rcases eq_or_lt_of_le hms with rfl | hlt'
  · rw [mul_div_cancel₀ _ hs'.ne']
  rcases eq_or_lt_of_le hm with hm' | hm'
  · subst m
    simp [total_one]
  · exact (hlt hm' hlt').le

theorem pathwiseLength_proof : pathwiseLength := by
  intro M hM t ht
  dsimp only
  let words := Finset.univ.image t
  let A := ↥words
  let f (i : Fin M) : A := ⟨t i,Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  let F (a : A) := {i : Fin M // f i = a}
  let s (a : A) := Fintype.card (F a)
  let K := Fintype.card A
  let E := ∑ m, ((t m).length : ℝ)
  let slope := total M/((M : ℝ)-1)
  have hm : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hd : 0 < (M : ℝ)-1 := by
    have h : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hk : K = countWords t := Fintype.card_coe words
  have hSurj : Function.Surjective f := by
    intro a
    obtain ⟨m,_,hm⟩ := Finset.mem_image.mp a.property
    exact ⟨m,Subtype.ext hm⟩
  have hPos (a : A) : 1 ≤ s a := by
    obtain ⟨m,hm⟩ := hSurj a
    exact Fintype.card_pos_iff.mpr ⟨⟨m,hm⟩⟩
  have hLe (a : A) : s a ≤ M := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : F a → Fin M) Subtype.val_injective
  let e : (Σ a : A, F a) ≃ Fin M := Equiv.sigmaFiberEquiv f
  have hSum : ∑ a, s a = M := by
    unfold s
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr e).trans (Fintype.card_fin M)
  have hKBound : K ≤ M := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hSurj
  have hKPos : 1 ≤ K := Fintype.card_pos_iff.mpr ⟨f ⟨0,by omega⟩⟩
  have hPrefix (a b : A) (h : a.val.IsPrefix b.val) : a = b := by
    obtain ⟨i,hi⟩ := hSurj a
    obtain ⟨j,hj⟩ := hSurj b
    subst a
    subst b
    exact Subtype.ext (ht i j h)
  have hCode (a : A) : ∃ c : Fin (s a) → List Bool, IsPrefixCode c ∧
      total (s a) = ∑ i, ((c i).length : ℝ) := (uniformPrefixLength_proof (s a) (hPos a)).1
  choose c hc hlen using hCode
  let idx (a : A) : F a ≃ Fin (s a) := Fintype.equivFin (F a)
  let graft (p : Σ a : A, F a) := p.1.val ++ c p.1 (idx p.1 p.2)
  have hGraft : IsPrefixCode graft := by
    rintro ⟨a,i⟩ ⟨b,j⟩ hh
    have ha : a.val.IsPrefix (graft ⟨b,j⟩) := (List.prefix_append _ _).trans hh
    have hb : b.val.IsPrefix (graft ⟨b,j⟩) := List.prefix_append _ _
    have hab : a = b := by
      rcases le_total a.val.length b.val.length with hab | hba
      · exact hPrefix a b (by
          rw [List.prefix_iff_eq_take.mp hb]
          exact List.prefix_take_iff.mpr ⟨ha,hab⟩)
      · exact (hPrefix b a (by
          rw [List.prefix_iff_eq_take.mp ha]
          exact List.prefix_take_iff.mpr ⟨hb,hba⟩)).symm
    subst b
    have h' := (List.prefix_append_right_inj a.val).mp hh
    have hidx := hc a (idx a i) (idx a j) h'
    cases (idx a).injective hidx
    rfl
  have hTotal : total M ≤ E + ∑ a, total (s a) := by
    let merged := graft ∘ e.symm
    have hmerged : IsPrefixCode merged := fun i j hp => e.symm.injective (hGraft _ _ hp)
    have hle := (uniformPrefixLength_proof M (by omega)).2
      (show (∑ m, ((merged m).length : ℝ)) ∈ _ from ⟨merged,hmerged,rfl⟩)
    refine hle.trans_eq ?_
    calc
      (∑ m, ((merged m).length : ℝ)) = ∑ p : Σ a : A, F a, ((graft p).length : ℝ) :=
        e.symm.sum_comp (fun p => ((graft p).length : ℝ))
      _ = (∑ p : Σ a : A, F a, (p.1.val.length : ℝ)) +
          (∑ p : Σ a : A, F a, ((c p.1 (idx p.1 p.2)).length : ℝ)) := by
        simp only [graft,List.length_append,Nat.cast_add,Finset.sum_add_distrib]
      _ = E + ∑ a, total (s a) := by
        congr 1
        · exact (e.symm.sum_comp (fun p => (p.1.val.length : ℝ))).symm
        · rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun a _ => ((idx a).sum_comp (fun i => ((c a i).length : ℝ))).trans (hlen a).symm
  have hWeight : (∑ a, ((s a : ℝ)-1)*slope) = ((M : ℝ)-K)*slope := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Nat.cast_sum,hSum]
    simp [K]
  have hBound : ∑ a, total (s a) ≤ ((M : ℝ)-K)*slope := by
    rw [← hWeight]
    exact Finset.sum_le_sum fun a _ => (small_tree_bound (hPos a) hM (hLe a)).1
  have hslope : ((M : ℝ)-1)*slope = total M := by unfold slope; exact mul_div_cancel₀ _ hd.ne'
  have hDivide : ((K : ℝ)-1)*slope / M = ((K : ℝ)-1)/((M : ℝ)-1)*ell M := by
    unfold slope total
    field_simp [hm.ne',hd.ne']
  rw [← hk,← hDivide]
  refine ⟨div_le_div_of_nonneg_right (by linarith only [hTotal,hBound,hslope]) hm.le,?_⟩
  intro hEq
  by_contra hEnds
  push_neg at hEnds
  have hLt : 1 < K := lt_of_le_of_ne hKPos (Ne.symm hEnds.1)
  have hKM : K < M := lt_of_le_of_ne hKBound hEnds.2
  obtain ⟨a,ha⟩ : ∃ a, 1 < s a := by
    by_contra hno
    push_neg at hno
    have hs : ∀ a, s a = 1 := fun a => le_antisymm (hno a) (hPos a)
    simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hSum
    exact hEnds.2 hSum
  have haM : s a < M := by
    letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp hLt
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨i,hi⟩ := hSurj b
    simpa only [Fintype.card_fin] using
      Fintype.card_lt_of_injective_not_surjective (Subtype.val : F a → Fin M) Subtype.val_injective
        (fun hsurj => by
          obtain ⟨j,rfl⟩ := hsurj i
          exact hb (hi.symm.trans j.property))
  have hStrict : ∑ a, total (s a) < ((M : ℝ)-K)*slope := by
    rw [← hWeight]
    exact Finset.sum_lt_sum (fun b _ => (small_tree_bound (hPos b) hM (hLe b)).1)
      ⟨a,Finset.mem_univ _,(small_tree_bound (hPos a) hM (hLe a)).2 ha haM⟩
  have hEq' : ((K : ℝ)-1)*slope = E := (div_left_inj' hm.ne').mp hEq
  linarith only [hEq',hTotal,hStrict,hslope]

end VLF.BEC
