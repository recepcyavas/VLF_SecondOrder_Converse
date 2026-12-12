module

public import VLFProof.CapacityProofs
public import VLFProof.FanoProofs
public import InfoTheoryLib.StateChannel.Basic

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

theorem high_posterior_information_le {W : X → Y → ℝ} (hw : dmc W)
    (hc : 0 < capacity W) {p : Fin M → ℝ} (hp : IsPMF p) (x : Fin M → X)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1/2)) (hh : high r p) :
    mutualInfoOf p (W ∘ x) ≤ cost X r := by
  letI := hw.1
  have hc' := hc.trans_le (capacity_le_log_card_input hw.2.2)
  have hcard : 2 ≤ Fintype.card X := by
    by_contra! hn
    have he : Fintype.card X = 1 := by
      have hp : 0 < Fintype.card X := Fintype.card_pos
      omega
    simp [he] at hc'
  obtain ⟨i,hi⟩ : ∃ i : Fin M, 0 < p i := by
    by_contra! h
    have hz : ∀ i, p i = 0 := fun i => le_antisymm (h i) (hp.nonneg i)
    simpa [hz] using hp.sum_eq_one
  let m := chooseMAP p i
  have hm : p m = peak p := (isLeast_chooseMAP (p := p) i).1
  let q := InfoTheory.dist p x
  have hq : IsPMF q := hp.dist x
  have hle : p m ≤ q (x m) := by
    have hh : (if x m = x m then p m else 0) ≤ q (x m) :=
      Finset.single_le_sum (f := fun j => if x j = x m then p j else 0)
        (fun j _ => by split <;> simp [hp.nonneg j]) (Finset.mem_univ m)
    simpa only [ite_true] using hh
  let a := 1 - q (x m)
  have ha : 0 ≤ a := sub_nonneg.mpr (hq.le_one _)
  have har : a ≤ r := by
    change 1-r < peak p at hh
    dsimp [a]
    linarith only [hle,hm,hh]
  have hcard' : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
  have hr' : r ≤ 1 - 1/(Fintype.card X : ℝ) := by
    have hd := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hcard'
    linarith [hr.2]
  have hmono := (qaryEntropy_strictMonoOn hcard).monotoneOn
    (show a ∈ Set.Icc (0 : ℝ) (1 - 1/(Fintype.card X : ℝ)) from ⟨ha,har.trans hr'⟩)
    (show r ∈ Set.Icc (0 : ℝ) (1 - 1/(Fintype.card X : ℝ)) from ⟨hr.1.le,hr'⟩) har
  have hFano : entropy q ≤ qaryEntropy (Fintype.card X) a := by
    have h := fano_no_side_info hq (x m)
    unfold qaryEntropy
    push_cast
    simpa [a,add_comm] using h
  have hcost : qaryEntropy (Fintype.card X) r = cost X r := by
    unfold qaryEntropy cost
    push_cast
    ring
  have hI : mutualInfoOf q W ≤ entropy q := by
    unfold mutualInfoOf
    rw [mutualInfo_eq_entropy_sub_condEntropy (jointOf_isPMF hq hw.2.2),
      entropyRV,dist_jointOf_fst hw.2.2]
    exact sub_le_self _ (condEntropy_nonneg (jointOf_isPMF hq hw.2.2) _ _)
  rw [mutualInfoOf_comp hp hw.2.2 x]
  exact hI.trans (hFano.trans (hcost ▸ hmono))

end VLF
