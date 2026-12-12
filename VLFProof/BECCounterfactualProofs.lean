module

public import VLFProof.BEC
public import Mathlib.Data.Fin.Tuple.Take

public noncomputable section
open scoped Classical
namespace VLF.BEC

private theorem restore_list {x y : List Erased}
    (h : x.map Option.isSome = y.map Option.isSome) :
    (x.filterMap id).length = (y.filterMap id).length ∧
      (x.filterMap id = y.filterMap id → x = y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have hh := List.cons.inj (by simpa only [List.map_cons] using h :
        a.isSome :: x.map Option.isSome = b.isSome :: y.map Option.isSome)
      obtain ⟨hl,he⟩ := ih hh.2
      cases a <;> cases b <;> simp_all

theorem received_take_prefix {n p : ℕ} (h : n ≤ p) (z : Hist Erased p) :
    (received (take h z)).IsPrefix (received z) := by
  have hh : List.ofFn (take h z) = (List.ofFn z).take n := Fin.ofFn_take_eq_take_ofFn h z
  unfold received
  rw [hh]
  exact ((List.ofFn z).take_prefix n).filterMap id

private theorem common_mask {M n p : ℕ} {d : Code Bool Erased M} {u : Fin 3} {b : ℕ → Bool}
    {i j : Fin M} {y : Hist Erased n} {z : Hist Erased p} (hn : n ≤ p)
    (hy : follows d u b i n y) (hz : follows d u b j p z) :
    (List.ofFn y).map Option.isSome = (List.ofFn (take hn z)).map Option.isSome := by
  rw [← List.ofFn_comp',← List.ofFn_comp']
  congr 1
  funext v
  change (y v).isSome = (z (Fin.castLE hn v)).isSome
  rw [hy.2 v,hz.2 (Fin.castLE hn v)]
  simp only [Fin.val_castLE]
  cases b v.val <;> simp

private theorem ordered_terminal {M n p : ℕ} {d : Code Bool Erased M} {u : Fin 3} {b : ℕ → Bool}
    {i j : Fin M} {y : Hist Erased n} {z : Hist Erased p} (hn : n ≤ p)
    (hy : follows d u b i n y) (hz : follows d u b j p z)
    (hp : (received y).IsPrefix (received z)) :
    received y = received z ∧ d.dec n u y = d.dec p u z := by
  obtain ⟨hlen,hrest⟩ := restore_list (common_mask hn hy hz)
  change (received y).length = (received (take hn z)).length at hlen
  have hf : received y = received (take hn z) := by
    rw [List.prefix_iff_eq_take.mp hp,List.prefix_iff_eq_take.mp (received_take_prefix hn z),hlen]
  have hyz : y = take hn z := List.ofFn_injective (hrest hf)
  have hnp : n = p := le_antisymm hn (le_of_not_gt fun hlt =>
    (hz.1.2 ⟨n,hlt⟩) (by simpa only [← hyz] using hy.1.1))
  subst p
  have hyz' : y = z := hyz
  subst z
  exact ⟨rfl,rfl⟩

theorem counterfactualPrefix_proof : counterfactualPrefix := by
  intro M d u b n y h
  dsimp only
  let t := fun m => received (y m)
  let g := fun m => d.dec (n m) u (y m)
  have hDec : ∀ i j, t i = t j → g i = g j := by
    intro i j hh
    rcases le_total (n i) (n j) with hle | hle
    · exact (ordered_terminal hle (h i) (h j) (show (t i).IsPrefix (t j) by rw [hh])).2
    · exact (ordered_terminal hle (h j) (h i) (show (t j).IsPrefix (t i) by rw [hh])).2.symm
  refine ⟨?_,hDec,?_⟩
  · intro i j hp
    rcases le_total (n i) (n j) with hle | hle
    · exact (ordered_terminal hle (h i) (h j) hp).1
    · have hlen := (restore_list (common_mask hle (h j) (h i))).1
      change (received (y j)).length = (received (take hle (y i))).length at hlen
      apply hp.eq_of_length_le
      change (received (y j)).length ≤ (received (y i)).length
      rw [hlen]
      exact (received_take_prefix hle (y i)).length_le
  · change (Finset.univ.filter (fun m => g m = m)).card ≤ (Finset.univ.image t).card
    apply Finset.card_le_card_of_injOn t
    · intro m _
      exact Finset.mem_image_of_mem t (Finset.mem_univ m)
    · intro i hi j hj hij
      have hgi := (Finset.mem_filter.mp hi).2
      have hgj := (Finset.mem_filter.mp hj).2
      exact hgi.symm.trans ((hDec i j hij).trans hgj)

end VLF.BEC
