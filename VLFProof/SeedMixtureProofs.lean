module

public import VLFProof.PathLawProofs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public noncomputable section
open InfoTheory MeasureTheory
open scoped Classical ENNReal
namespace VLF

variable {X Y : Type} [Fintype Y] {M S K : ℕ}

/-- Replace the seed law and use the encoder and decoder of the selected old seed. -/
@[expose] def reseed (d : Scheme X Y M S) (f : Fin K → Fin S) (q : Fin K → ℝ) : Scheme X Y M K :=
  ⟨q, fun n v y => d.enc n (f v.1,v.2) y, fun n u y => d.halt n (f u) y,
    fun n u y => d.dec n (f u) y⟩

abbrev SeedHistory (Y : Type) (M : ℕ) := Σ n : ℕ, Fin M × Hist Y n

@[expose] def seedAtom (u : Fin S) (a : SeedHistory Y M) : Atom Y M S :=
  ⟨a.1,(u,a.2.1),a.2.2⟩

@[expose] def seedAtomEquiv : Fin S × SeedHistory Y M ≃ Atom Y M S where
  toFun v := seedAtom v.1 v.2
  invFun v := (seedAt v,⟨v.1,msg v,v.2.2⟩)
  left_inv := by rintro ⟨u,n,m,y⟩; rfl
  right_inv := by rintro ⟨n,⟨u,m⟩,y⟩; rfl

/-- The unweighted terminal mass of an encoder and decoder with a fixed seed. -/
@[expose] def fixedSeedMass (W : X → Y → ℝ) (d : Scheme X Y M S) (u : Fin S)
    (a : SeedHistory Y M) : ℝ :=
  if first d a.1 u a.2.2 then
    fbLaw (uniformPMF (Fin M)) W (fun n m y => d.enc n (u,m) y) a.1 a.2 else 0

omit [Fintype Y] in
private theorem fbLaw_seed_factor (W : X → Y → ℝ) (d : Scheme X Y M S) (u : Fin S)
    (n : ℕ) (m : Fin M) (y : Hist Y n) :
    fbLaw (prior d) W d.enc n ((u,m),y) =
      d.seed u * fbLaw (uniformPMF (Fin M)) W (fun n m y => d.enc n (u,m) y) n (m,y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fbLaw (prior d) W d.enc n ((u,m),Fin.init y) * W (d.enc n (u,m) (Fin.init y)) (y (Fin.last n)) =
      d.seed u * (fbLaw (uniformPMF (Fin M)) W (fun n m y => d.enc n (u,m) y) n (m,Fin.init y) *
        W (d.enc n (u,m) (Fin.init y)) (y (Fin.last n)))
    rw [ih,mul_assoc]

theorem mass_seedAtom {X Y : Type} [Fintype Y] {M S : ℕ}
    (W : X → Y → ℝ) (d : Scheme X Y M S) (u : Fin S)
    (a : SeedHistory Y M) : mass W d (seedAtom u a) = d.seed u * fixedSeedMass W d u a := by
  rcases a with ⟨n,m,y⟩
  unfold mass fixedSeedMass seedAtom seedAt
  rw [fbLaw_seed_factor]
  split <;> simp

theorem fixedSeedMass_reseed {X Y : Type} [Fintype Y] {M S K : ℕ}
    (W : X → Y → ℝ) (d : Scheme X Y M S) (f : Fin K → Fin S)
    (q : Fin K → ℝ) (u : Fin K) (a : SeedHistory Y M) :
    fixedSeedMass W (reseed d f q) u a = fixedSeedMass W d (f u) a := by
  rfl

theorem fixedSeedMass_nonneg {W : X → Y → ℝ} (hw : IsChannel W) {d : Scheme X Y M S}
    (hM : 0 < M) (u : Fin S) (a : SeedHistory Y M) : 0 ≤ fixedSeedMass W d u a := by
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  unfold fixedSeedMass
  split
  · exact (fbLaw_isPMF uniformPMF_isPMF hw a.1).nonneg _
  · exact le_rfl

/-- A code can fail to stop on some paths, but its total terminal mass is at most one. -/
theorem mass_summable_le_one {W : X → Y → ℝ} (hw : dmc W)
    {d : Scheme X Y M S} (hM : 0 < M) (hq : IsPMF d.seed) :
    Summable (mass W d) ∧ ∑' a, mass W d a ≤ 1 := by
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨μ,hμ⟩ := pathExistence_proof W inferInstance hw M S d hM hq
  let := hμ.1
  have hs : (∑' a, μ (terminalFiber d a)) ≤ 1 := by
    rw [← measure_iUnion (terminalFiber_disjoint d) (terminalFiber_measurable d)]
    exact prob_le_one
  have hsum : Summable (fun a => (μ (terminalFiber d a)).toReal) :=
    ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hs)
  have hf (a : Atom Y M S) : (μ (terminalFiber d a)).toReal = mass W d a :=
    terminalFiber_measure_real hμ a
  refine ⟨hsum.congr hf,?_⟩
  have ht : (∑' a, (μ (terminalFiber d a)).toReal) = (∑' a, μ (terminalFiber d a)).toReal :=
    (ENNReal.tsum_toReal_eq (fun a => measure_ne_top μ (terminalFiber d a))).symm
  simp_rw [hf] at ht
  rw [ht]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)

theorem fixedSeedMass_summable_le_one {W : X → Y → ℝ} (hw : dmc W)
    {d : Scheme X Y M S} (hM : 0 < M) (u : Fin S) :
    Summable (fixedSeedMass W d u) ∧ ∑' a, fixedSeedMass W d u a ≤ 1 := by
  let e : Scheme X Y M 1 := reseed d (fun _ => u) (fun _ => 1)
  have hp : IsPMF e.seed := ⟨fun _ => zero_le_one,by simp [e,reseed]⟩
  obtain ⟨hs,hle⟩ := mass_summable_le_one hw hM hp
  let E : SeedHistory Y M ≃ Atom Y M 1 :=
    { toFun := seedAtom 0
      invFun := fun a => ⟨a.1,msg a,a.2.2⟩
      left_inv := by rintro ⟨n,m,y⟩; rfl
      right_inv := by
        rintro ⟨n,⟨j,m⟩,y⟩
        have he : j = 0 := Subsingleton.elim _ _
        subst j
        rfl }
  have h (a : SeedHistory Y M) : mass W e (E a) = fixedSeedMass W d u a := by
    change mass W e (seedAtom 0 a) = _
    rw [mass_seedAtom,fixedSeedMass_reseed]
    exact one_mul _
  refine ⟨(E.summable_iff.mpr hs).congr h,?_⟩
  rw [← E.tsum_eq] at hle
  exact (tsum_congr h).symm.trans_le hle

/-- Seed atoms expose the finite convex combination behind the terminal statistics. -/
theorem seed_tsum {Y : Type} [Fintype Y] {M S : ℕ} {f : Atom Y M S → ℝ} (hf : Summable f) :
    ∑' a, f a = ∑ u, ∑' a, f (seedAtom u a) := by
  rw [← seedAtomEquiv.tsum_eq]
  have hh : Summable (fun a => f (seedAtomEquiv a)) := seedAtomEquiv.summable_iff.mpr hf
  rw [hh.tsum_prod,tsum_fintype]
  rfl

theorem positive_seed_terminalMass_eq_one {W : X → Y → ℝ} (hw : dmc W)
    {d : Scheme X Y M S} (hd : regular W d) (u : Fin S) (hu : 0 < d.seed u) :
    (∑' a, fixedSeedMass W d u a) = 1 := by
  have h := hd.2.2.1.tsum_eq
  rw [seed_tsum hd.2.2.1.summable] at h
  simp_rw [mass_seedAtom,tsum_mul_left] at h
  let F := fun j => d.seed j * (1-∑' a, fixedSeedMass W d j a)
  have hn (j : Fin S) : 0 ≤ F j :=
    mul_nonneg (hd.2.1.nonneg j) (sub_nonneg.mpr ((fixedSeedMass_summable_le_one hw hd.1 j).2))
  have hsum : ∑ j, F j = 0 := by
    unfold F
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hd.2.1.sum_eq_one,h,sub_self]
  have hu0 : F u = 0 := le_antisymm (hsum ▸ Finset.single_le_sum (fun j _ => hn j)
    (Finset.mem_univ u)) (hn u)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left hu.ne')).symm


theorem seed_tsum_nonneg_of_sections {Y : Type} [Fintype Y] {M S : ℕ}
    {f : Atom Y M S → ℝ} (hn : ∀ a, 0 ≤ f a)
    (hs : ∀ u, Summable (fun a => f (seedAtom u a))) : Summable f := by
  apply seedAtomEquiv.summable_iff.mp
  exact (summable_prod_of_nonneg (fun a => hn (seedAtomEquiv a))).mpr
    ⟨hs, Summable.of_finite⟩

theorem positive_seed_time_summable {W : X → Y → ℝ} {d : Scheme X Y M S}
    (hd : regular W d) (u : Fin S) (hu : 0 < d.seed u) :
    Summable (fun a => fixedSeedMass W d u a * (a.1 : ℝ)) := by
  have hinj : Function.Injective (seedAtom (Y := Y) (M := M) u) := by
    intro a b h
    have he : seedAtomEquiv (u,a) = seedAtomEquiv (u,b) := h
    exact congrArg Prod.snd (seedAtomEquiv.injective he)
  have hh := hd.2.2.2.comp_injective hinj
  apply (hh.mul_left (d.seed u)⁻¹).congr
  intro a
  change (d.seed u)⁻¹*(mass W d (seedAtom u a)*(a.1:ℝ)) = _
  rw [mass_seedAtom,mul_assoc,← mul_assoc,inv_mul_cancel₀ hu.ne',one_mul]

theorem reseed_regular {W : X → Y → ℝ} (hw : dmc W) {d : Scheme X Y M S}
    (hd : regular W d) (f : Fin K → Fin S) {q : Fin K → ℝ} (hq : IsPMF q)
    (hf : ∀ u, 0 < q u → 0 < d.seed (f u)) : regular W (reseed d f q) := by
  have hn (a : Atom Y M K) : 0 ≤ mass W (reseed d f q) a := by
    have hh : seedAtom (seedAt a) (⟨a.1,msg a,a.2.2⟩ : SeedHistory Y M) = a := rfl
    rw [← hh,mass_seedAtom,fixedSeedMass_reseed]
    exact mul_nonneg (hq.nonneg _) (fixedSeedMass_nonneg hw.2.2 hd.1 _ _)
  obtain ⟨hs,_⟩ := mass_summable_le_one hw hd.1 (d := reseed d f q) hq
  refine ⟨hd.1,hq,?_,?_⟩
  · apply hs.hasSum_iff.mpr
    rw [seed_tsum hs]
    simp_rw [mass_seedAtom,fixedSeedMass_reseed,tsum_mul_left]
    calc
      _ = ∑ u, q u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : 0 < q u
        · change q u * (∑' a, fixedSeedMass W d (f u) a) = q u
          rw [positive_seed_terminalMass_eq_one hw hd (f u) (hf u hu),mul_one]
        · have h := le_antisymm (le_of_not_gt hu) (hq.nonneg u)
          change q u * _ = q u
          simp [h]
      _ = _ := hq.sum_eq_one
  · apply seed_tsum_nonneg_of_sections (fun a => mul_nonneg (hn a) (Nat.cast_nonneg _))
    intro u
    simp_rw [mass_seedAtom,fixedSeedMass_reseed]
    change Summable (fun a => q u * fixedSeedMass W d (f u) a * (a.1:ℝ))
    simp_rw [mul_assoc]
    by_cases hu : 0 < q u
    · exact (positive_seed_time_summable hd (f u) (hf u hu)).mul_left _
    · have hh := le_antisymm (le_of_not_gt hu) (hq.nonneg u)
      simp [hh]

@[expose] def seedPerformance (W : X → Y → ℝ) (d : Scheme X Y M S) (u : Fin S) : ℝ × ℝ :=
  (∑' a : SeedHistory Y M, fixedSeedMass W d u a * (a.1:ℝ),
   ∑' a : SeedHistory Y M, fixedSeedMass W d u a * flag (d.dec a.1 u a.2.2 ≠ a.2.1))

theorem performance_eq_seed_sum {W : X → Y → ℝ} (hw : IsChannel W)
    {d : Scheme X Y M S} (hd : regular W d) :
    (mean W d,error W d) = ∑ u, d.seed u • seedPerformance W d u := by
  apply Prod.ext
  · change mean W d = AddMonoidHom.fst _ _ (∑ u, d.seed u • seedPerformance W d u)
    rw [map_sum,mean,avg,seed_tsum hd.2.2.2]
    simp_rw [mass_seedAtom,mul_assoc,tsum_mul_left]
    rfl
  · have he : integrable W d (fun a => flag (estimate d a ≠ msg a)) :=
      integrable_of_bounded hw hd (K := 1) (fun a => by unfold flag; split <;> norm_num)
    change error W d = AddMonoidHom.snd _ _ (∑ u, d.seed u • seedPerformance W d u)
    rw [map_sum,error,prob,avg,seed_tsum he]
    simp_rw [mass_seedAtom,mul_assoc,tsum_mul_left]
    rfl

theorem seedPerformance_reseed (W : X → Y → ℝ) (d : Scheme X Y M S)
    (f : Fin K → Fin S) (q : Fin K → ℝ) (u : Fin K) :
    seedPerformance W (reseed d f q) u = seedPerformance W d (f u) := by
  unfold seedPerformance
  simp_rw [fixedSeedMass_reseed]
  rfl

end VLF
