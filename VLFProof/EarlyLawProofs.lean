module

public import VLFProof.EarlyProofs
public import VLFProof.StoppedDriftProofs
public import InfoTheoryLib.Network.RelayCode

public noncomputable section
open InfoTheory MeasureTheory Real
open scoped Classical
namespace VLF.Early

variable {X Y : Type} [Fintype X] [Fintype Y] {M n : ℕ}

theorem doneAs_eq_of_doneAs {X Y : Type} [Fintype X] [Fintype Y] {M n : ℕ}
    {d : Code X Y M} {u : Fin 3} {y : Hist Y n} {m j : Fin M}
    (hm : doneAs d u y m) (hj : doneAs d u y j) : m = j := by
  obtain ⟨k,hk,hstop,hdec⟩ := hm
  obtain ⟨l,hl,hstop',hdec'⟩ := hj
  have h : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have hh := hstop'.2 ⟨k,h⟩
      exact False.elim (hh hstop.1)
    · exact h
    · have hh := hstop.2 ⟨l,h⟩
      exact False.elim (hh hstop'.1)
  subst l
  exact hdec.symm.trans hdec'

theorem hit_iff_truncatedDecoder {d : Code X Y M} (hM : 0 < M) (z : Window Y M n) :
    hit d z ↔ (∃ m, doneAs d z.1.1 z.2 m) ∧ truncatedDecoder d hM z.1.1 z.2 = z.1.2 := by
  constructor
  · intro hz
    have hh : ∃ m, doneAs d z.1.1 z.2 m := ⟨z.1.2,hz⟩
    refine ⟨hh,?_⟩
    rw [truncatedDecoder,dite_eq_left hh]
    exact doneAs_eq_of_doneAs (Classical.choose_spec hh) hz
  · rintro ⟨h,he⟩
    rw [truncatedDecoder,dite_eq_left h] at he
    change doneAs d z.1.1 z.2 z.1.2
    rw [← he]
    exact Classical.choose_spec h

omit [Fintype X] [Fintype Y] in
private theorem physicalAt_prod (W : X → Y → ℝ) (d : Code X Y M) (z : Window Y M n) :
    physicalAt W d n z = prior d z.1 * ∏ i, W (inputAt d z i) (z.2 i) := by
  rcases z with ⟨m,y⟩
  exact fbLaw_eq_prod n m y

theorem likelihood_factor {W : X → Y → ℝ} (hw : IsChannel W) {p : X → ℝ} (hp : optimal W p)
    (d : Code X Y M) (z : Window Y M n) :
    physicalAt W d n z = referenceAt W p d n z * likelihood W p d z := by
  have h : ∀ i : Fin n, W (inputAt d z i) (z.2 i) =
      outDist p W (z.2 i) *
        (if 0 < outDist p W (z.2 i) then W (inputAt d z i) (z.2 i)/outDist p W (z.2 i) else 0) := by
    intro i
    have ho := outDist_isPMF hp.1 hw
    have hac := (relEntropy_le_capacity hp.1 hw hp.2 (inputAt d z i)).1
    by_cases hq : 0 < outDist p W (z.2 i)
    · rw [ite_eq_left hq,mul_div_cancel₀ _ hq.ne']
    · have hq0 := le_antisymm (le_of_not_gt hq) (ho.nonneg (z.2 i))
      simp only [ite_eq_right hq,mul_zero,hac (z.2 i) hq0]
  rw [physicalAt_prod,referenceAt,prodDist,iidPMF,likelihood,mul_assoc,← Finset.prod_mul_distrib]
  exact congrArg (prior d z.1 * ·) (Finset.prod_congr rfl fun i _ => h i)

theorem log_likelihood_of_positive {W : X → Y → ℝ} (hw : IsChannel W) {p : X → ℝ}
    (hp : optimal W p) {d : Code X Y M} (_hd : regular W d) (z : Window Y M n)
    (hz : 0 < physicalAt W d n z) :
    0 < likelihood W p d z ∧ log (likelihood W p d z) = infoSum W p d z := by
  have rowpos (i : Fin n) : 0 < W (inputAt d z i) (z.2 i) := by
    by_contra! h
    have hzero := le_antisymm h ((hw _).nonneg _)
    have hp0 : (∏ j : Fin n, W (inputAt d z j) (z.2 j)) = 0 := by
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
    rw [physicalAt_prod,hp0,mul_zero] at hz
    exact lt_irrefl _ hz
  have qpos (i : Fin n) : 0 < outDist p W (z.2 i) := by
    have ho := outDist_isPMF hp.1 hw
    have hac := (relEntropy_le_capacity hp.1 hw hp.2 (inputAt d z i)).1
    exact lt_of_le_of_ne (ho.nonneg _) (fun h => (rowpos i).ne' (hac _ h.symm))
  unfold likelihood infoSum
  simp only [ite_eq_left (qpos _)]
  refine ⟨Finset.prod_pos fun i _ => div_pos (rowpos i) (qpos i),?_⟩
  rw [Real.log_prod (fun i _ => (div_pos (rowpos i) (qpos i)).ne')]
  rfl

theorem earlySuccess_eq_physicalAt {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}
    {W : X → Y → ℝ} (hw : dmc W)
    {d : Code X Y M} (hd : regular W d) (n : ℕ) :
    earlySuccess W d n = eventProb (physicalAt W d n) (hit d) := by
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨μ,hμ⟩ := pathExistence_proof W inferInstance hw M 3 d hd.1 hd.2.1
  let := hμ.1
  have hstop := (hasSum_mass_iff_ae_stops hμ).mp hd.2.2.1
  let f := fun w : Path Y M 3 => flag (hit d (cylinder n w))
  have hh (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      hit d (cylinder n w) ↔ estimate d a = msg a ∧ τ a ≤ n := by
    obtain ⟨hr,hc⟩ : reaches d w a.1 ∧ cylinder a.1 w = a.2 := ha
    have hm : w.1.2 = msg a := congrArg (fun z => z.1.2) hc
    have hu : w.1.1 = seedAt a := congrArg (fun z => z.1.1) hc
    constructor
    · rintro ⟨k,hk,hs,he⟩
      have hs' : reaches d w k := hs
      have hh := reaches_unique hs' hr
      subst k
      have he' : d.dec a.1 w.1.1 (cylinder a.1 w).2 = w.1.2 := he
      rw [hm,hu,congrArg Prod.snd hc] at he'
      exact ⟨he',hk⟩
    · rintro ⟨he,hk⟩
      refine ⟨a.1,hk,hr,?_⟩
      change d.dec a.1 w.1.1 (cylinder a.1 w).2 = w.1.2
      rw [hm,hu,congrArg Prod.snd hc]
      exact he
  have hEq := (transfer_terminal_integral hμ hstop
    (f := f) (g := fun a => flag (estimate d a = msg a ∧ τ a ≤ n))
    (fun a w ha => congrArg flag (propext (hh a w ha)))).2
    (integrable_prefix_function n (fun z => flag (hit d z)))
  have hi := physical_prefix_integral hw.2.2 hd.1 hd.2.1 hμ n (fun z => flag (hit d z))
  change (∫ w, f w ∂μ) = _ at hi
  rw [hi] at hEq
  unfold earlySuccess VLF.prob
  rw [← hEq]
  unfold eventProb InfoTheory.prob physicalAt flag
  rw [Finset.sum_filter]
  simp_rw [mul_ite,mul_one,mul_zero]

theorem referenceAt_hit_le {W : X → Y → ℝ} (hw : IsChannel W)
    {p : X → ℝ} (hp : optimal W p) {d : Code X Y M} (hd : regular W d) (n : ℕ) :
    eventProb (referenceAt W p d n) (hit d) ≤ 1/(M:ℝ) := by
  let J := iidPMF (outDist p W) n
  have hJ : IsPMF J := iidPMF_isPMF (outDist_isPMF hp.1 hw) n
  have hM : 0 < M := hd.1
  let test := fun z : Window Y M n => truncatedDecoder d hM z.1.1 z.2 = z.1.2
  have htest : eventProb (referenceAt W p d n) test = 1/(M:ℝ) := by
    unfold eventProb InfoTheory.prob
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
    let q := (1/(M:ℝ))
    have he (u : Fin 3) :
        (∑ m : Fin M, ∑ y : Hist Y n, @ite ℝ (test ((u,m),y)) (Classical.propDecidable _) (referenceAt W p d n ((u,m),y)) 0) =
          d.seed u*q := by
      rw [Finset.sum_comm]
      have ht (m y) : test ((u,m),y) = (truncatedDecoder d hM u y = m) := rfl
      have hr (m y) : referenceAt W p d n ((u,m),y) = d.seed u*q*J y := by
        unfold referenceAt prodDist prior uniformPMF q J
        rw [Fintype.card_fin]
        rfl
      simp_rw [ht,hr,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← Finset.mul_sum]
      rw [hJ.sum_eq_one,mul_one]
    change (∑ u : Fin 3, ∑ m : Fin M, ∑ y : Hist Y n,
      @ite ℝ (test ((u,m),y)) (Classical.propDecidable _) (referenceAt W p d n ((u,m),y)) 0) = _
    simp_rw [he]
    rw [← Finset.sum_mul,hd.2.1.sum_eq_one,one_mul]
  rw [← htest]
  unfold eventProb InfoTheory.prob
  simp only [Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : hit d z
  · have hh : test z := ((hit_iff_truncatedDecoder hd.1 z).mp h).2
    simp [h,hh]
  · have hP := (prior_isPMF hd.1 hd.2.1).prodDist hJ
    by_cases hh : test z
    · rw [ite_eq_right h,ite_eq_left hh]
      exact hP.nonneg z
    · simp [h,hh]

theorem lawComparison_proof (W : X → Y → ℝ) : lawComparison W := by
  intro hw hc p hp M d hd n
  dsimp only
  let P := physicalAt W d n
  let Q := referenceAt W p d n
  let L := likelihood W p d (n := n)
  have hP : IsPMF P := fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw.2.2 n
  have hQ : IsPMF Q := (prior_isPMF hd.1 hd.2.1).prodDist
    (iidPMF_isPMF (outDist_isPMF hp.1 hw.2.2) n)
  have hL (z : Window Y M n) : P z = Q z * L z := likelihood_factor hw.2.2 hp d z
  have htest := referenceAt_hit_le hw.2.2 hp hd n
  refine ⟨hP,hQ,hL,log_likelihood_of_positive hw.2.2 hp hd,hit_iff_truncatedDecoder,
    earlySuccess_eq_physicalAt hw hd n,htest,?_⟩
  intro ξ hξ
  let B := fun z => hit d z ∧ L z < (M:ℝ)*exp (-ξ)
  change eventProb P B = expect Q (fun z => L z*flag (B z)) ∧
    eventProb P B ≤ (M:ℝ)*exp (-ξ)*eventProb Q (hit d) ∧ eventProb P B ≤ exp (-ξ)
  have he : eventProb P B = expect Q (fun z => L z*flag (B z)) := by
    unfold eventProb InfoTheory.prob expect flag
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : B z
    · have hz' : hit d z ∧ L z < (M:ℝ)*exp (-ξ) := hz
      simp only [ite_eq_left hz',ite_eq_left hz,mul_one,hL z,mul_comm (Q z)]
    · have hz' : ¬ (hit d z ∧ L z < (M:ℝ)*exp (-ξ)) := hz
      simp only [ite_eq_right hz',ite_eq_right hz,mul_zero,zero_mul]
  have hmono : eventProb P B ≤ (M:ℝ)*exp (-ξ)*eventProb Q (hit d) := by
    unfold eventProb InfoTheory.prob
    simp only [Finset.sum_filter,Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : B z
    · have hh := hz.1
      simp only [ite_eq_left hz,ite_eq_left hh]
      rw [hL z,mul_comm (Q z)]
      exact mul_le_mul_of_nonneg_right hz.2.le (hQ.nonneg z)
    · rw [ite_eq_right hz]
      split
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) (hQ.nonneg z)
      · simp
  refine ⟨he,hmono,hmono.trans ?_⟩
  calc
    _ ≤ (M:ℝ)*exp (-ξ)*(1/(M:ℝ)) :=
      mul_le_mul_of_nonneg_left htest (by positivity)
    _ = _ := by
      have hM : (M:ℝ) ≠ 0 := by exact_mod_cast hd.1.ne'
      field_simp

end VLF.Early
