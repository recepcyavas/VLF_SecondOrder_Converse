module

public import VLFProof.PointwiseProofs
public import Mathlib.Analysis.Convex.Jensen

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem rowKL_le_cOne {W : X → Y → ℝ} (hfin : finiteCOne W) (x z : X) :
    relEntropyReal (W x) (W z) ≤ cOne W := by
  have h := (finiteCOne_iff_sameSupport W).mp hfin
  have hh : (relEntropyReal (W x) (W z) : EReal) ≤ maxKL W := by
    rw [← relEntropy_of_absCont (h x z)]
    exact (le_iSup (fun k => relEntropy (W x) (W k)) z).trans
      (le_iSup (fun j => ⨆ k, relEntropy (W j) (W k)) x)
  exact EReal.toReal_le_toReal hh (EReal.coe_ne_bot _) hfin.ne

theorem row_to_output_KL_le_mean {p : X → ℝ} (hp : IsPMF p) {W : X → Y → ℝ}
    (hw : IsChannel W) (hs : sameSupport W) (x : X) :
    relEntropyReal (W x) (outDist p W) ≤ ∑ z, p z * relEntropyReal (W x) (W z) := by
  have h := (relEntropyReal_convexOn (α := Y)).map_sum_le (t := Finset.univ) (w := p)
    (p := fun z => (W x,W z)) (fun z _ => hp.nonneg z) hp.sum_eq_one
    (fun z _ => show IsPMF (W x) ∧ IsPMF (W z) ∧ AbsCont (W x) (W z) from
      ⟨hw x,hw z,hs x z⟩)
  have hsums : (∑ z, p z • (W x,W z)) = (W x,outDist p W) := by
    apply Prod.ext
    · change AddMonoidHom.fst _ _ (∑ z, p z • (W x,W z)) = W x
      rw [map_sum]
      funext y
      simp [Finset.sum_apply,← Finset.sum_mul,hp.sum_eq_one]
    · change AddMonoidHom.snd _ _ (∑ z, p z • (W x,W z)) = outDist p W
      rw [map_sum]
      funext y
      simp [Finset.sum_apply,outDist]
  rw [hsums] at h
  exact h

theorem rowOutput_le_one_sub_mul_cOne {p : X → ℝ} (hp : IsPMF p) {W : X → Y → ℝ}
    (hw : IsChannel W) (hfin : finiteCOne W) (x : X) :
    relEntropyReal (W x) (outDist p W) ≤ (1 - p x) * cOne W := by
  have hs := (finiteCOne_iff_sameSupport W).mp hfin
  have hh := row_to_output_KL_le_mean hp hw hs x
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), relEntropyReal_self, mul_zero, add_zero] at hh
  refine hh.trans ?_
  have hp' : ∑ z ∈ Finset.univ.erase x, p z = 1 - p x := by
    have he := Finset.sum_erase_add (Finset.univ : Finset X) p (Finset.mem_univ x)
    rw [hp.sum_eq_one] at he
    linarith
  calc
    _ ≤ ∑ z ∈ Finset.univ.erase x, p z * cOne W :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (rowKL_le_cOne hfin x z) (hp.nonneg z)
    _ = _ := by rw [← Finset.sum_mul,hp']

theorem capacity_lt_cOne {W : X → Y → ℝ} (hw : dmc W) (hc : 0 < capacity W)
    (hfin : finiteCOne W) : capacity W < cOne W := by
  let := hw.1
  obtain ⟨p,hp,hC⟩ := exists_capacity_eq hw.2.2
  have hsome : ∃ x, 0 < p x := by
    by_contra! hr
    have hz : ∀ x, p x = 0 := fun x => le_antisymm (hr x) (hp.nonneg x)
    simpa [hz] using hp.sum_eq_one
  obtain ⟨x,hx⟩ := hsome
  have hle := rowOutput_le_one_sub_mul_cOne hp hw.2.2 hfin x
  have hrow := relEntropy_eq_capacity hp hw.2.2 hC hx
  rw [hrow] at hle
  have hpos : 0 < cOne W := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hp.le_one x)) h
    linarith
  nlinarith only [hle, mul_pos hx hpos]

theorem strictCapacityGap_proof (W : X → Y → ℝ) : strictCapacityGap W := by
  intro hw hc
  by_cases hf : finiteCOne W
  · obtain ⟨x⟩ := hw.1
    have hrow : (relEntropyReal (W x) (W x) : EReal) ≤ maxKL W := by
      rw [← relEntropy_of_absCont ((finiteCOne_iff_sameSupport W).mp hf x x)]
      exact (le_iSup (fun z => relEntropy (W x) (W z)) x).trans
        (le_iSup (fun z => ⨆ t, relEntropy (W z) (W t)) x)
    have hbot : maxKL W ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hrow
    rw [← EReal.coe_toReal hf.ne hbot, EReal.coe_lt_coe_iff]
    exact capacity_lt_cOne hw hc hf
  · have ht : maxKL W = ⊤ := top_unique (le_of_not_gt hf)
    exact ht ▸ EReal.coe_lt_top _


theorem lambdaMin_pos_le_one {W : X → Y → ℝ} (hw : dmc W) (hfin : finiteCOne W) :
    0 < lambdaMin W ∧ lambdaMin W ≤ 1 := by
  let A := {l : ℝ | ∃ x z y, 0 < W z y ∧ l = W x y / W z y}
  have hfinA : A.Finite := by
    apply (Set.finite_range (fun t : X × X × Y => W t.1 t.2.2 / W t.2.1 t.2.2)).subset
    rintro l ⟨x,z,y,_,rfl⟩
    exact ⟨(x,z,y),rfl⟩
  have hone : (1 : ℝ) ∈ A := by
    obtain ⟨x⟩ := hw.1
    obtain ⟨y,hy⟩ : ∃ y, 0 < W x y := by
      by_contra! h
      have hz : ∀ y, W x y = 0 := fun y => le_antisymm (h y) ((hw.2.2 x).nonneg y)
      simpa [hz] using (hw.2.2 x).sum_eq_one
    exact ⟨x,x,y,hy,(div_self hy.ne').symm⟩
  obtain ⟨hmem,hle⟩ := (show A.Nonempty from ⟨1,hone⟩).isLeast_csInf hfinA
  obtain ⟨x,z,y,hy,hr⟩ := hmem
  have hs := (finiteCOne_iff_sameSupport W).mp hfin
  have hx : 0 < W x y := lt_of_le_of_ne ((hw.2.2 x).nonneg y)
    (fun hz => hy.ne' (hs z x y hz.symm))
  refine ⟨?_, hle hone⟩
  change 0 < sInf A
  rw [hr]
  exact div_pos hx hy

theorem observation_absCont_of_sameSupport {X Y : Type} [Fintype X] [Fintype Y] {W : X → Y → ℝ}
    (hs : sameSupport W) {M S : ℕ} (d : Scheme X Y M S) :
    ∀ n (u : Fin S) (y : Hist Y n) (m m' : Fin M),
      observation W d n m (u,y) = 0 → observation W d n m' (u,y) = 0 := by
  intro n
  induction n with
  | zero => intro u y m m' h; exact h
  | succ n ih =>
    intro u y m m'
    simp only [observation,fbLaw]
    intro h
    rcases mul_eq_zero.mp h with h | h
    · rw [show fbLaw d.seed W (fun k u => d.enc k (u,m')) n (u,Fin.init y) = 0 from
        ih u (Fin.init y) m m' h,zero_mul]
    · rw [hs (d.enc n (u,m') (Fin.init y)) (d.enc n (u,m) (Fin.init y)) _ h,mul_zero]

theorem supportFacts_proof (W : X → Y → ℝ) : supportFacts W := by
  intro hw
  refine ⟨finiteCOne_iff_sameSupport W,fun hfin => ?_⟩
  have hl := lambdaMin_pos_le_one hw hfin
  refine ⟨hl.1,hl.2,?_⟩
  intro M d hM hd n u y
  have hp := rho_isPMF hw.2.2 hd n u y
  have hM₀ : 0 < M := by omega
  let P := uniformPMF (Fin M)
  have hP (m : Fin M) : 0 < P m := by
    have hm : (0 : ℝ) < M := by exact_mod_cast hM₀
    change 0 < 1 / (Fintype.card (Fin M) : ℝ)
    simpa using one_div_pos.mpr hm
  let q := outDist P (observation W d n) (u,y)
  have hpos : ∀ m, 0 < rho W d n u y m := by
    intro m
    by_cases hq : q = 0
    · change 0 < (if q = 0 then P m else P m * observation W d n m (u,y) / q)
      rw [ite_eq_left hq]
      exact hP m
    · have hqpos : 0 < q := lt_of_le_of_ne
        (Finset.sum_nonneg fun j _ => mul_nonneg (hP j).le
          ((observation_isChannel hw.2.2 hd.2.1 n j).nonneg _)) (Ne.symm hq)
      have hn : observation W d n m (u,y) ≠ 0 := by
        intro hz
        have hall := observation_absCont_of_sameSupport ((finiteCOne_iff_sameSupport W).mp hfin) d n u y m
        apply hq
        unfold q outDist
        exact Finset.sum_eq_zero fun j _ => by rw [hall j hz,mul_zero]
      change 0 < (if q = 0 then P m else P m * observation W d n m (u,y) / q)
      rw [ite_eq_right hq]
      exact div_pos (mul_pos (hP m) (lt_of_le_of_ne
        ((observation_isChannel hw.2.2 hd.2.1 n m).nonneg _) hn.symm)) hqpos
  refine ⟨hp,fun m => ⟨hpos m,?_⟩⟩
  have hother : ∃ j : Fin M, j ≠ m := by
    let a : Fin M := ⟨0,by omega⟩
    let b : Fin M := ⟨1,by omega⟩
    by_cases h : a = m
    · exact ⟨b,fun h' => by have hEq := congrArg Fin.val (h'.trans h.symm); contradiction⟩
    · exact ⟨a,h⟩
  obtain ⟨j,hj⟩ := hother
  have hle := Finset.single_le_sum (s := Finset.univ.erase m)
    (fun k _ => (hp.nonneg k)) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin M)) (rho W d n u y)
    (Finset.mem_univ m)
  rw [hp.sum_eq_one] at hsum
  linarith [hpos j]

end VLF
