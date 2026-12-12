import VLFProof

/-! Independent alignment checks for VLF converse v1.7.3.
Run from the project root with lake env lean review/AlignmentChecks.lean. -/

open VLF InfoTheory Real Filter Asymptotics MeasureTheory
open scoped Classical ENNReal Topology
namespace VLFAlignment173
noncomputable section

-- Probe the unrestricted notation on a binary, noiseless channel.
def p : Fin 2 → ℝ := fun _ => 1/2
def P : Fin 2 → Bool → ℝ := fun i y =>
  if i = 0 then (if y then 0 else 1) else (if y then 1 else 0)
example : IsPMF p ∧ IsChannel P ∧ ∀ i, 0 < p i ∧ p i < 1 := by
  refine ⟨⟨fun _ => by norm_num [p],by norm_num [p,Fin.sum_univ_two]⟩,?_,fun _ => by norm_num [p]⟩
  intro i
  refine ⟨fun y => ?_,?_⟩
  · fin_cases i <;> cases y <;> norm_num [P]
  · fin_cases i <;> norm_num [P,Fintype.sum_bool]

example : relEntropy (P 0) (P 1) = ⊤ := by
  apply relEntropy_eq_top_iff.mpr
  intro h
  have hm := h false (by norm_num [P])
  norm_num [P] at hm

example : maxKL P = ⊤ := by
  have hh : relEntropy (P 0) (P 1) = ⊤ := by
    apply relEntropy_eq_top_iff.mpr
    intro h
    have hm := h false (by norm_num [P])
    norm_num [P] at hm
  apply top_unique
  rw [← hh]
  exact (le_iSup (fun j => relEntropy (P 0) (P j)) 1).trans
    (le_iSup (fun i => ⨆ j, relEntropy (P i) (P j)) 0)

example : VLF.chiSq (P 0) (P 1) = ⊤ := by
  apply VLF.chiSq_eq_top_iff.mpr
  intro h
  have he := h false (by norm_num [P])
  norm_num [P] at he

example : ejs p P = ⊤ := by
  refine ejs_eq_top_iff.mpr ⟨0,by norm_num [p],?_⟩
  intro h
  have he := h false (by norm_num [other,outDist,p,P,Fin.sum_univ_two])
  norm_num [P] at he

-- A singular row of weight zero must disappear before taking the extended sum.
example : ejs (fun i : Fin 3 => if i = 2 then 0 else 1/2)
    (fun i y => if i = 2 then P 1 y else P 0 y) = 0 := by
  have hpm : IsPMF (fun i : Fin 3 => if i = 2 then (0:ℝ) else 1/2) := by
    refine ⟨fun i => ?_,by norm_num [Fin.sum_univ_succ]⟩
    split <;> norm_num
  have hrows : IsChannel (fun (i : Fin 3) y => if i = 2 then P 1 y else P 0 y) := by
    intro i
    refine ⟨fun y => ?_,?_⟩
    · cases y <;> by_cases h : i = 2 <;> norm_num [h,P]
    · by_cases h : i = 2 <;> norm_num [h,P,Fintype.sum_bool]
  have lt (i : Fin 3) : (if i = 2 then (0:ℝ) else 1/2) < 1 := by split <;> norm_num
  rw [ejs_eq_sum_relEntropy hpm hrows lt]
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  fin_cases i
  · norm_num [other,outDist,Fin.sum_univ_succ,P,relEntropy,AbsCont,
      relEntropyReal,Fintype.sum_bool,Bool.forall_bool]
  · norm_num [other,outDist,Fin.sum_univ_succ,P,relEntropy,AbsCont,
      relEntropyReal,Fintype.sum_bool,Bool.forall_bool]
  · norm_num at hi'

example : ¬ finiteCOne P := by
  intro h
  have hn := (finiteCOne_iff_sameSupport P).mp h 0 1 false (by norm_num [P])
  norm_num [P] at hn

example : BEC.optimum 3 (1/5) (1/3) = 25/24 := by
  have hk : BEC.k 3 = 1 := by decide
  norm_num [BEC.optimum,BEC.transmit,BEC.ell,hk]
example : BEC.optimum 8 (1/5) (7/8) = 0 := by
  norm_num [BEC.optimum,BEC.transmit]
example : BEC.checkedSolution 2 (1/5) 1 = some (0,0) := by
  norm_num [BEC.checkedSolution,Set.mem_Ico,Set.mem_Icc]
example : BEC.checkedSolution 8 (1/5) (7/8) = some (0,0) := by
  norm_num [BEC.checkedSolution,Set.mem_Ico,Set.mem_Icc,BEC.transmit,BEC.optimum]
example : BEC.checkedSolution 2 1 0 = none := by
  norm_num [BEC.checkedSolution,Set.mem_Ico]
example : weightedLog 0 = ⊤ := by simp [weightedLog]
example : (1:ℝ)/2 = 1 - peak p := by
  have hp : peak p = 1/2 := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨0,rfl⟩, by rintro x ⟨j,rfl⟩; exact le_rfl⟩
  rw [hp]
  norm_num

-- Check the denominator and both closed regions of the exact BEC theorem.
open InfoTheory.CoverThomas in
example (h : BEC.devassyZeroInput) (m : ℕ) (hm : 2 ≤ m)
    (δ ε : ℝ) (hδ : 0 ≤ δ ∧ δ < 1) :
    (0 ≤ ε ∧ ε ≤ 1-1/(m:ℝ) →
      IsLeast {t : ℝ | ∃ d : Scheme Bool (Option Bool) m 3,
        regular (bec δ) d ∧ error (bec δ) d ≤ ε ∧ mean (bec δ) d = t}
        (((m:ℝ)*(1-ε)-1)/((m:ℝ)-1) *
          (((Nat.log 2 m:ℝ)+2*(1-(2:ℝ)^(Nat.log 2 m)/(m:ℝ)))/(1-δ)))) ∧
    (1-1/(m:ℝ) ≤ ε ∧ ε ≤ 1 →
      IsLeast {t : ℝ | ∃ d : Scheme Bool (Option Bool) m 3,
        regular (bec δ) d ∧ error (bec δ) d ≤ ε ∧ mean (bec δ) d = t} 0) :=
  BEC.minimumLength_proof h m hm δ hδ ε

variable {X Y : Type} [Fintype X] [Fintype Y] (W : X → Y → ℝ)
-- Test the converse without assuming the achievability input or the expansion.
example (hE : ejsInput Y) (hS : sibsonInput W)
    (hW : Nonempty X ∧ Nonempty Y ∧ IsChannel W)
    (hC : 0 < capacity W) (hF : maxKL W < ⊤)
    (bar η t : ℝ) (hb : 0 < bar ∧ bar < 1)
    (hη : 0 < η ∧ η < (maxKL W).toReal) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℝ,
      (0 < e ∧ e ≤ bar ∧ log (1/e) ≤ ((maxKL W).toReal - η)*n) →
      log (↑(sSup {m : ℕ | ∃ d : Code X Y m, valid W d n e}) : ℝ) ≤
        (n*capacity W+binEntropy e)/(1-e) -
          capacity W/(maxKL W).toReal * max (log n) (log (1/e)) +
          t*max (log n) (log (1/e)) :=
  uniformConverse_proof W hE hS ⟨hW,hC,hF⟩ bar hb η hη t ht

-- The channel has unrestricted support and the original code need not be MAP.
example (hS : sibsonInput W) (e : ℝ) (s : Family X Y)
    (hc : dmc W) (hp : 0 < capacity W) (he : 0 < e ∧ e < 1)
    (hd : ∀ j, valid W (s.code j) (s.N j) e) (hN : Tendsto s.N atTop atTop)
    (hR : Tendsto (fun j => log (s.M j) / s.N j) atTop (𝓝 (capacity W / (1-e)))) :
    Tendsto (fun j => VLF.prob W (s.code j) (fun a =>
      ¬ (1/2 < 1 - peak (terminal W (s.code j) a) ↔
        estimate (mapCode W (s.code j)) a ≠ msg a))) atTop (𝓝 0) :=
  (firstOrderStructure_proof W hS e s ⟨hc,hp,he,hd,hN,hR⟩).1.2.2.2.1

example (hE : ejsInput Y) (hS : sibsonInput W) (e : ℝ) (s : Family X Y)
    (h : firstOrder W e s) (hf : maxKL W < ⊤)
    (h2 : (fun j => log (s.M j) - (capacity W*s.N j/(1-e) -
      capacity W/(maxKL W).toReal*log (s.N j))) =o[atTop] (fun j => log (s.N j))) :
    (fun j => accumulated W (s.code j) (fun p Q =>
       flag (1 - (log (s.N j)*log (log (s.N j))) ^ (-(1:ℝ)/3) < peak p) *
       ((maxKL W).toReal - (ejs p Q).toReal))) =o[atTop] (fun j => log (s.N j)) :=
  (secondOrderStructure_proof W hE hS e s ⟨h,hf,h2⟩).2.2.2.2

-- Recheck the lower bound with its constant before the gap parameter.
example (h : Ach.yavasTanInput W) (hc : mainChannel W) (bar : ℝ)
    (hb : 0 < bar ∧ bar < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, (0 < η ∧ η < cOne W) →
      ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, (0 < ε ∧ ε ≤ bar ∧ log (1/ε) ≤ (cOne W-η)*n) →
        n*capacity W/(1-ε) - capacity W/cOne W * max (log n) (log (1/ε))
          - (1-capacity W/cOne W)*log (max (log n) (log (1/ε))) - K ≤ logM W n ε := by
  let : Nonempty X := hc.1.1
  let : Nonempty Y := hc.1.2.1
  exact Ach.uniformAchievability_of_witness W (operationalMaximum_proof W)
    (Ach.uniformWitness_proof W h (Ach.reduceSeeds_proof W)) hc bar hb

-- Reconstruct the revised (110) as the conditional finite-history average.
example (hE : ejsInput Y) (hc : mainChannel W) (m : ℕ) (p : Fin m → ℝ)
    (x : Fin m → X) (hp : VLF.interior p) :
    expect (outDist p (W ∘ x)) (fun y => potential (posterior p (W ∘ x) y)) - potential p =
      (ejs p (W ∘ x)).toReal - mutualInfoOf p (W ∘ x) := by
  have hP : IsChannel (W ∘ x) := fun i => hc.1.2.2 (x i)
  have hS : sameSupport (W ∘ x) := fun i j =>
    (finiteCOne_iff_sameSupport W).mp hc.2.2 (x i) (x j)
  rw [ejs_eq_real_of_support hp hP hS,EReal.toReal_coe]
  exact (oneStepDrifts_proof W hE hc m p x hp).2.2.1

-- Reconstruct the revised (112). The slack 1/r and both powers are inside the positive part.
example (hE : ejsInput Y) (hw : mainChannel W) (m : ℕ) (hm : 3 ≤ m)
    (d : Code X Y m) (hd : regular W d) (r : ℝ) (hr : 0 < r ∧ r < 1/2)
    (hcost : binEntropy r + r*log ((Fintype.card X : ℝ)-1) < capacity W) :
    (capacity W - (binEntropy r + r*log ((Fintype.card X : ℝ)-1))) / cOne W *
      max (avg W d (fun a => potential (terminal W d a)) - log ((m:ℝ)/(m-1)) -
          (1/r + 1/(2*lambdaMin W^3*r^2))) 0 ≤
      accumulated W d (fun p Q => capacity W - mutualInfoOf p Q) :=
  (driftComparison_proof W hE hw m d hm hd).2 r hr hcost

-- At time zero, posterior tie value 1/2 is on the clear side.
example : ¬ (1/2 < θ p) := by
  have hp : peak p = 1/2 := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨0,rfl⟩, by rintro x ⟨j,rfl⟩; exact le_rfl⟩
  rw [θ,hp]
  norm_num
example (w : Path Y 1 3) (d : Code X Y 1) (h : ¬ stops d w) :
    hitTime d w = ⊤ ∧ decision d w = none :=
  ⟨hitTime_eq_top_iff.mpr h,decision_eq_none_iff.mpr (hitTime_eq_top_iff.mpr h)⟩

example : renyiD 1 (P 0) (P 1) = ⊤ := by
  apply renyiD_eq_top_iff.mpr
  intro h
  have he := h false (by norm_num [P])
  norm_num [P] at he

example {m : ℕ} (d : Code X Y m) (f : Atom Y m 3 → ℝ) :
    checkedConditional W d (fun _ => False) f = none :=
  checkedConditional_null (by simp [VLF.prob,avg,flag]) f

example : checkedMaximum W 3 1 = none := by
  simp [checkedMaximum]

example : ¬ sameSupport P := by
  intro h
  have he := h 0 1 false (by norm_num [P])
  norm_num [P] at he

example : (p 0 = p 1) ∧ chooseMAP p 1 = 0 := by
  refine ⟨rfl,?_⟩
  have h := isLeast_chooseMAP (p := p) 1
  apply Fin.ext
  have h0 : p 0 = peak p := by
    change 1/2 = peak p
    symm
    apply IsGreatest.csSup_eq
    exact ⟨⟨0,rfl⟩, by rintro x ⟨j,rfl⟩; exact le_rfl⟩
  exact Nat.eq_zero_of_le_zero (h.2 (show (0:Fin 2) ∈ {m | p m = peak p} from h0))

-- A history with no indicated stop is never a hit in an auxiliary finite window.
example {M n : ℕ} (d : Code X Y M) (z : Early.Window Y M n)
    (h : ∀ k (hkn : k ≤ n), ¬ d.halt k z.1.1 (VLF.take hkn z.2)) :
    ¬ Early.hit d z := by
  rintro ⟨k,hk,hfirst,_⟩
  exact h k hk hfirst.1

-- A normalized terminal law is a genuine restriction.
example {M : ℕ} (d : Code X Y M) (h : ∀ n u y, ¬ d.halt n u y) :
    ¬ regular W d := by
  intro hr
  have hzero : mass W d = fun _ => 0 := by
    funext a
    exact ite_eq_right (fun hF => h a.1 (seedAt a) a.2.2 hF.1)
  have hm := hr.2.2.1.tsum_eq
  rw [hzero,tsum_zero] at hm
  exact zero_ne_one hm

-- The entropy penalty is subtracted. Use the displayed constants without project aliases.
example (m : ℕ) (hm : 3 ≤ m) (p : Fin m → ℝ) (hp : IsPMF p) :
    renyi (1+2/log ((m:ℝ)-1)) p ≤
    θ p * log ((m:ℝ)-1) - (1+log ((1+exp (-2))/2))*θ p*(1-θ p)*log ((m:ℝ)-1)
      + (exp 1 + exp (-1)) :=
  pointwiseRenyi_proof m hm p hp

example (hw : dmc W) (hc : 0 < capacity W) :
    ∃ (K : ℝ) (m₀ : ℕ), 0 < K ∧ 2 ≤ m₀ ∧
      ∀ (m : ℕ) (d : Code X Y m), m₀ ≤ m → regular W d →
        (1 - error W d) * log m / capacity W - K*Real.sqrt (log m) ≤
          avg W d (fun a => (τ a : ℝ) * flag (estimate d a = msg a)) :=
  Early.correctTime_proof W hw hc

-- The source proposition for the erasure channel only supplies zero-error achievability.
open InfoTheory.CoverThomas in
example (hz : BEC.devassyZeroInput) (m : ℕ) (hm : 2 ≤ m) (δ : ℝ)
    (hδ : 0 ≤ δ ∧ δ < 1) :
    ∃ d : Scheme Bool (Option Bool) m 2, regular (bec δ) d ∧ error (bec δ) d = 0 ∧
      mean (bec δ) d ≤ BEC.ell m/(1-δ) :=
  hz m hm δ hδ


-- Build a family satisfying the entire antecedent of Theorem 2(b) from the
-- operational maximum and the proved fixed-error expansion. Budget j+1 avoids zero.
theorem attainingFamily (hE : ejsInput Y) (hS : sibsonInput W)
    (hY : Ach.yavasTanInput W) (hw : mainChannel W) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) 1) :
    ∃ s : Family X Y, secondOrder W e s := by
  let N := fun j : ℕ => ((j+1:ℕ):ℝ)
  let M := fun j : ℕ => mStar W (N j) e
  have hpos (j : ℕ) : 0 < N j := by unfold N; positivity
  have feasible (j : ℕ) : ∃ d : Code X Y (M j), valid W d (N j) e :=
    (operationalMaximum_proof W hw.1 (N j) e (hpos j) ⟨he.1.le,he.2⟩).1
  choose d hd using feasible
  let s : Family X Y := ⟨N,M,d⟩
  have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop := tendsto_add_atTop_nat 1
  have hN : Tendsto N atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hshift
  have hUniform := (fundamentalExpansion_proof W hE hS hY).2.2
  have hFixed := fixedError_of_uniform W hUniform hw e he
  have hRem : (fun j => log (M j) - (capacity W*N j/(1-e) -
      capacity W/cOne W*log (N j))) =o[atTop] (fun j => log (N j)) := by
    have hm := hFixed.comp_tendsto hshift
    refine hm.congr' ?_ Filter.EventuallyEq.rfl
    exact Eventually.of_forall fun j => by
      change log (M j) - (N j*capacity W/(1-e)-_) = _
      rw [mul_comm (N j)]
  have hLog : (fun j => log (N j)) =o[atTop] N :=
    isLittleO_log_id_atTop.comp_tendsto hN
  have hRate := ((hRem.trans hLog).tendsto_div_nhds_zero.sub
    (hLog.tendsto_div_nhds_zero.const_mul (capacity W/cOne W))).add
      (tendsto_const_nhds (x := capacity W/(1-e)))
  simp only [mul_zero,sub_zero,zero_add] at hRate
  refine ⟨s,⟨hw.1,hw.2.1,he,hd,hN,hRate.congr ?_⟩,hw.2.2,hRem⟩
  intro j
  change (log (M j) - (capacity W*N j/(1-e) - capacity W/cOne W*log (N j)))/N j -
    capacity W/cOne W*(log (N j)/N j) + capacity W/(1-e) = log (M j)/N j
  rw [sub_div,sub_div,div_right_comm (capacity W*N j),mul_div_cancel_right₀ _ (hpos j).ne',
    mul_div_assoc (capacity W/cOne W)]
  ring

#print axioms attainingFamily

-- Inspect the universal quantifier on each message and every observable event.
example [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hw : dmc W) (m : ℕ) (d : Code X Y m) (hd : regular W d) (i : Fin m)
    (B : Set (Atom Y m 3)) (hB : @MeasurableSet _ (observed Y m 3) B) :
    VLF.prob W d (fun a => msg a = i ∧ a ∈ B) =
      avg W d (fun a => terminal W d a i * flag (a ∈ B)) :=
  ((paddedPosterior_proof W inferInstance hw m d hd).2.2 i).2 B hB

-- No capacity or support hypothesis is needed in the stopped Rényi estimate.
example (hw : dmc W) (m : ℕ) (d : Code X Y m) (hd : regular W d)
    (a : ℝ) (ha : 1 < a) :
    log m - avg W d (fun z => renyi a (terminal W d z)) ≤
      sibsonCapacity W a * mean W d := stoppedRenyi_proof W hw m d hd a ha

example (hS : sibsonInput W) (hw : dmc W) (hc : 0 < capacity W)
    (p : X → ℝ) (hp : optimal W p) (m : ℕ) (d : Code X Y m)
    (N e : ℝ) (hd : valid W d N e) (hm : 3 ≤ m) (he : e < 1-1/(m:ℝ)) :
    avg W d (fun z => risk W d z * (1-risk W d z)) ≤
      (bCh W p^2*N/(4*log ((m:ℝ)-1)) + (capacity W*N+binEntropy e-(1-e)*log m) + cZero) /
       (kappa*log ((m:ℝ)-1)) := terminalConcentration_proof W hS hw hc p hp m d N e hd hm he

example (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (e : ℝ) (hz : Measurable Z) (hr : ∀ᵐ w ∂μ, Z w ∈ Set.Icc (0 : ℝ) 1)
    (he : (∫ w, Z w ∂μ) ≤ e) :
    let v := ∫ w, Z w*(1-Z w) ∂μ
    0 < v → v < (1-e)/4 →
      ENNReal.ofReal ((1-e-2*v)*log ((1-e-2*v)/(2*v))-exp (-1)) ≤
        ∫⁻ w, if Z w = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal ((1-Z w)*log (1/Z w)) ∂μ :=
  scalarBound_proof Ω μ Z e hz hr he

#check @VLF.mainStatements_proof
#check @VLF.lemmaStatements_proof
#check @VLF.uniformConverse_proof
#check @VLF.firstOrderStructure_proof
#check @VLF.secondOrderStructure_proof
#check @VLF.BEC.stoppedCount_proof
#check @VLF.BEC.minimumLength_proof
#check @VLF.Early.correctTime_proof
#check @VLF.Ach.reduceSeeds_proof
#print VLF.Ach.yavasTanInput
#print VLF.BEC.devassyZeroInput
#print VLF.ejsInput
#print VLF.sibsonInput
end
end VLFAlignment173

