module

public import VLFProof.BECProofs
public import VLFProof.SeedMixtureProofs

public noncomputable section
open InfoTheory InfoTheory.CoverThomas
open scoped Classical
namespace VLF.BEC

variable {M : ℕ}

@[expose] def addGuess (d : Scheme Bool Erased M 2) (q : ℝ) (guess : Fin M) :
    Code Bool Erased M where
  seed := Fin.lastCases (1-q) (fun u => q*d.seed u)
  enc n v y := Fin.lastCases false (fun u => d.enc n (u,v.2) y) v.1
  halt n u y := Fin.lastCases True (fun v => d.halt n v y) u
  dec n u y := Fin.lastCases guess (fun v => d.dec n v y) u

private theorem addGuess_mass_old (W : Bool → Erased → ℝ) (d : Scheme Bool Erased M 2)
    (q : ℝ) (guess : Fin M) (u : Fin 2) (a : SeedHistory Erased M) :
    fixedSeedMass W (addGuess d q guess) u.castSucc a = fixedSeedMass W d u a := by
  have he : (fun n m y => (addGuess d q guess).enc n (u.castSucc,m) y) =
      (fun n m y => d.enc n (u,m) y) := by
    funext n m y
    simp [addGuess]
  have hh : first (addGuess d q guess) a.1 u.castSucc a.2.2 ↔ first d a.1 u a.2.2 := by
    simp [first,addGuess]
  unfold fixedSeedMass
  rw [propext hh,he]

private theorem addGuess_mass_last (W : Bool → Erased → ℝ) (d : Scheme Bool Erased M 2)
    (q : ℝ) (guess : Fin M) (a : SeedHistory Erased M) :
    fixedSeedMass W (addGuess d q guess) (Fin.last 2) a = if a.1 = 0 then 1/(M:ℝ) else 0 := by
  obtain ⟨n,m,y⟩ := a
  cases n with
  | zero =>
    have h : first (addGuess d q guess) 0 (Fin.last 2) y := by
      refine ⟨?_,fun i => Fin.elim0 i⟩
      simp only [addGuess,Fin.lastCases_last]
    unfold fixedSeedMass
    rw [ite_eq_left h,ite_eq_left rfl]
    simp only [fbLaw,uniformPMF,Fintype.card_fin]
  | succ n =>
    have h : ¬ first (addGuess d q guess) (n+1) (Fin.last 2) y := by
      intro hh
      exact (hh.2 ⟨0,Nat.zero_lt_succ n⟩) (by simp only [addGuess,Fin.lastCases_last])
    unfold fixedSeedMass
    rw [ite_eq_right h,ite_eq_right (Nat.succ_ne_zero n)]

theorem tsum_time_zero {f : SeedHistory Erased M → ℝ}
    (hf : ∀ a, 0 < a.1 → f a = 0) :
    ∑' a, f a = ∑ m, f ⟨0,m,Fin.elim0⟩ := by
  let g : Fin M → SeedHistory Erased M := fun m => ⟨0,m,Fin.elim0⟩
  have hg : Function.Injective g := fun m m' h => by
    cases h
    rfl
  rw [tsum_eq_sum (s := Finset.univ.image g),Finset.sum_image (fun _ _ _ _ h => hg h)]
  rintro ⟨n,m,y⟩ ha
  apply hf
  change 0 < n
  by_contra hn
  have he : n = 0 := by omega
  subst n
  exact ha (Finset.mem_image.mpr ⟨m,Finset.mem_univ _,by
    have hy : y = Fin.elim0 := Subsingleton.elim _ _
    subst y
    rfl⟩)

theorem addGuess_regular {W : Bool → Erased → ℝ} (hw : dmc W)
    {d : Scheme Bool Erased M 2} (hd : regular W d) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (guess : Fin M) : regular W (addGuess d q guess) := by
  let c := addGuess d q guess
  have hm : 0 < (M : ℝ) := by exact_mod_cast hd.1
  have hs : IsPMF c.seed := by
    refine ⟨fun u => ?_,?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) u
      · simpa only [c,addGuess,Fin.lastCases_last] using sub_nonneg.mpr hq.2
      · simpa [c,addGuess] using mul_nonneg hq.1 (hd.2.1.nonneg i)
    · rw [Fin.sum_univ_castSucc]
      simp only [c,addGuess,Fin.lastCases_castSucc,Fin.lastCases_last,← Finset.mul_sum,hd.2.1.sum_eq_one,mul_one]
      ring
  have hOld : ∀ u : Fin 2, ∀ a, mass W c (seedAtom u.castSucc a) = q * mass W d (seedAtom u a) := by
    intro u a
    rw [mass_seedAtom,mass_seedAtom,addGuess_mass_old]
    simp [c,addGuess,mul_assoc]
  have hLast : (∑' a, mass W c (seedAtom (Fin.last 2) a)) = 1-q := by
    rw [tsum_time_zero (f := fun a => mass W c (seedAtom (Fin.last 2) a)) (fun a ha => by
      rw [mass_seedAtom,addGuess_mass_last,ite_eq_right ha.ne',mul_zero])]
    simp only [c,mass_seedAtom,addGuess_mass_last]
    change (∑ _ : Fin M, c.seed (Fin.last 2)*(if (0:ℕ)=0 then 1/(M:ℝ) else 0)) = _
    simp only [ite_true,← Finset.mul_sum,c,addGuess,Fin.lastCases_last,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hm.ne']
  obtain ⟨hSum,_⟩ := mass_summable_le_one hw hd.1 hs
  refine ⟨hd.1,hs,hSum.hasSum_iff.mpr ?_,?_⟩
  · rw [seed_tsum hSum,Fin.sum_univ_castSucc,hLast]
    simp_rw [hOld,tsum_mul_left,← Finset.mul_sum,← seed_tsum hd.2.2.1.summable,
      hd.2.2.1.tsum_eq,mul_one]
    ring
  · apply seed_tsum_nonneg_of_sections (f := fun a => mass W c a * (τ a : ℝ))
    · intro a
      have hmEq : mass W c a = c.seed (seedAt a)*fixedSeedMass W c (seedAt a) ⟨a.1,msg a,a.2.2⟩ :=
        mass_seedAtom W c (seedAt a) ⟨a.1,msg a,a.2.2⟩
      rw [hmEq]
      exact mul_nonneg (mul_nonneg (hs.nonneg _) (fixedSeedMass_nonneg hw.2.2 hd.1 _ _)) (Nat.cast_nonneg _)
    · intro u
      refine Fin.lastCases ?_ (fun j => ?_) u
      · have hz (a : SeedHistory Erased M) :
            mass W c (seedAtom (Fin.last 2) a) * (τ (seedAtom (Fin.last 2) a) : ℝ) = 0 := by
          rw [mass_seedAtom,addGuess_mass_last]
          by_cases h : a.1=0 <;> simp [h,τ,seedAtom]
        simp_rw [hz]
        exact summable_zero
      · have hinj : Function.Injective (seedAtom (Y := Erased) (M := M) j) := fun a b h =>
          congrArg Prod.snd (seedAtomEquiv.injective (show seedAtomEquiv (j,a) = seedAtomEquiv (j,b) from h))
        simp_rw [hOld,mul_assoc]
        exact (hd.2.2.2.comp_injective hinj).mul_left _

/-- Performance of the specified three-seed construction, before forgetting the code. -/
theorem addGuess_performance {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    {d : Scheme Bool Erased M 2} (hd : regular (bec δ) d)
    (hzero : error (bec δ) d = 0) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (guess : Fin M) :
    regular (bec δ) (addGuess d q guess) ∧
      error (bec δ) (addGuess d q guess) = (1-q) * (1 - 1 / (M : ℝ)) ∧
      mean (bec δ) (addGuess d q guess) = q * mean (bec δ) d := by
  let c := addGuess d q guess
  have hw : dmc (bec δ) := ⟨inferInstance,inferInstance,bec_isChannel hδ.1 hδ.2.le⟩
  have hc : regular (bec δ) c := addGuess_regular hw hd hq guess
  have hOld (u : Fin 2) : seedPerformance (bec δ) c u.castSucc = seedPerformance (bec δ) d u := by
    unfold seedPerformance
    simp only [c,addGuess_mass_old]
    simp only [addGuess,Fin.lastCases_castSucc]
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
  have hLast : seedPerformance (bec δ) c (Fin.last 2) = (0,1-1/(M:ℝ)) := by
    apply Prod.ext
    · change (∑' a, fixedSeedMass (bec δ) c (Fin.last 2) a * (a.1:ℝ)) = 0
      simp only [c,addGuess_mass_last]
      have h (a : SeedHistory Erased M) :
          (if a.1 = 0 then 1/(M:ℝ) else 0)*(a.1:ℝ) = 0 := by
        by_cases ha : a.1 = 0 <;> simp [ha]
      simp_rw [h,tsum_zero]
    · change (∑' a, fixedSeedMass (bec δ) c (Fin.last 2) a *
          flag (c.dec a.1 (Fin.last 2) a.2.2 ≠ a.2.1)) = _
      rw [tsum_time_zero (fun a ha => by
        rw [show c = addGuess d q guess from rfl,addGuess_mass_last,ite_eq_right ha.ne',zero_mul])]
      simp only [c,addGuess_mass_last]
      simp only [addGuess,Fin.lastCases_last]
      change ∑ m : Fin M, (1/(M:ℝ))*flag (guess ≠ m) = _
      rw [← Finset.mul_sum]
      have hg (m : Fin M) : flag (guess ≠ m) = 1-flag (guess = m) := by by_cases h : guess=m <;> simp [flag,h]
      simp_rw [hg]
      rw [Finset.sum_sub_distrib]
      have hs : (∑ m : Fin M, flag (guess = m)) = 1 := by
        rw [Finset.sum_eq_single guess]
        · simp [flag]
        · intro m _ hm
          simp [flag,Ne.symm hm]
        · simp
      rw [hs]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      field_simp [hm]
  have hPerf := performance_eq_seed_sum hw.2.2 hc
  rw [Fin.sum_univ_castSucc,hLast] at hPerf
  simp_rw [hOld] at hPerf
  have hSeed (u : Fin 2) : c.seed u.castSucc = q*d.seed u := by simp only [c,addGuess,Fin.lastCases_castSucc]
  have hSeedLast : c.seed (Fin.last 2) = 1-q := by simp only [c,addGuess,Fin.lastCases_last]
  simp only [hSeed,hSeedLast,mul_smul,← Finset.smul_sum,← performance_eq_seed_sum hw.2.2 hd,hzero] at hPerf
  refine ⟨hc,?_,?_⟩
  · simpa [add_comm] using congrArg Prod.snd hPerf
  · simpa using congrArg Prod.fst hPerf

theorem guessMixture_proof : guessMixture := by
  intro M _ δ hδ d hd hzero q hq
  exact ⟨_, addGuess_performance hδ hd hzero hq ⟨0,hd.1⟩⟩

end VLF.BEC
