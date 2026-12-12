module

public import VLFProof.CodeProofs
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public noncomputable section

open InfoTheory MeasureTheory
open scoped Classical ENNReal

namespace VLF

variable {X Y : Type} {M S : ℕ}

theorem take_cylinder {k n : ℕ} (h : k ≤ n) (w : Path Y M S) :
    take h (cylinder n w).2 = (cylinder k w).2 := rfl

theorem reaches_unique {d : Scheme X Y M S} {w : Path Y M S} {n k : ℕ}
    (hn : reaches d w n) (hk : reaches d w k) : n = k := by
  rcases lt_trichotomy n k with hlt | he | hlt
  · exact False.elim ((hk.2 ⟨n,hlt⟩) hn.1)
  · exact he
  · exact False.elim ((hn.2 ⟨k,hlt⟩) hk.1)

theorem timeIndex_eq_of_reaches {d : Scheme X Y M S} {w : Path Y M S} {n : ℕ}
    (hn : reaches d w n) : timeIndex d w = n := by
  have hs : stops d w := ⟨n,hn⟩
  rw [timeIndex,hitTime,dite_eq_left hs,ENat.toNat_natCast]
  exact reaches_unique (Nat.find_spec hs) hn

@[expose] def terminalFiber (d : Scheme X Y M S) (a : Atom Y M S) : Set (Path Y M S) :=
  {w | reaches d w a.1 ∧ cylinder a.1 w = a.2}

theorem terminalFiber_eq (d : Scheme X Y M S) (a : Atom Y M S) :
    terminalFiber d a =
      if first d a.1 (seedAt a) a.2.2 then {w | cylinder a.1 w = a.2} else ∅ := by
  ext w
  by_cases hf : first d a.1 (seedAt a) a.2.2
  · rw [ite_eq_left hf]
    refine ⟨And.right, fun hw => ⟨?_, hw⟩⟩
    change first d a.1 (cylinder a.1 w).1.1 (cylinder a.1 w).2
    rw [hw]
    exact hf
  · rw [ite_eq_right hf]
    refine ⟨fun ⟨hr,hc⟩ => hf ?_, False.elim⟩
    change first d a.1 (cylinder a.1 w).1.1 (cylinder a.1 w).2 at hr
    rw [hc] at hr
    exact hr

theorem terminalFiber_disjoint (d : Scheme X Y M S) :
    Pairwise (fun a b => Disjoint (terminalFiber d a) (terminalFiber d b)) := by
  rintro ⟨n,z⟩ ⟨k,v⟩ hne
  rw [Set.disjoint_left]
  intro w hw hw'
  have hn : reaches d w n := hw.1
  have hk : reaches d w k := hw'.1
  have h : n = k := reaches_unique hn hk
  subst k
  exact hne (congrArg (Sigma.mk n) (hw.2.symm.trans hw'.2))

theorem iUnion_terminalFiber (d : Scheme X Y M S) :
    ⋃ a, terminalFiber d a = {w | stops d w} := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.1,ha.1⟩,
    fun ⟨n,hn⟩ => ⟨⟨n,cylinder n w⟩,hn,rfl⟩⟩

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem cylinder_measurable {Y : Type} {M S : ℕ} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (n : ℕ) : Measurable (cylinder (Y := Y) (M := M) (S := S) n) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
  exact (measurable_pi_apply i.val).comp measurable_snd

theorem terminalFiber_measurable (d : Scheme X Y M S) (a : Atom Y M S) :
    MeasurableSet (terminalFiber d a) := by
  rw [terminalFiber_eq]
  split
  · exact (measurableSet_singleton _).preimage (cylinder_measurable a.1)
  · exact MeasurableSet.empty

theorem terminalFiber_measure_real {X Y : Type} {M S : ℕ} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Y] {W : X → Y → ℝ} {d : Scheme X Y M S}
    {μ : Measure (Path Y M S)} (hμ : physical W d μ) (a : Atom Y M S) :
    μ.real (terminalFiber d a) = mass W d a := by
  rw [terminalFiber_eq]
  unfold mass
  split_ifs
  · exact hμ.2 a.1 a.2
  · simp


theorem hasSum_mass_iff_ae_stops [Fintype Y] {W : X → Y → ℝ} {d : Scheme X Y M S}
    {μ : Measure (Path Y M S)} (hμ : physical W d μ) :
    HasSum (mass W d) 1 ↔ ∀ᵐ w ∂μ, stops d w := by
  let := hμ.1
  have hstops : MeasurableSet {w : Path Y M S | stops d w} := by
    rw [← iUnion_terminalFiber]
    exact MeasurableSet.iUnion (terminalFiber_measurable d)
  change HasSum (mass W d) 1 ↔ {w | stops d w} ∈ ae μ
  rw [mem_ae_iff_prob_eq_one hstops]
  have hsum : μ {w | stops d w} = ∑' a, μ (terminalFiber d a) := by
    rw [← iUnion_terminalFiber, measure_iUnion (terminalFiber_disjoint d) (terminalFiber_measurable d)]
  have hs : Summable (mass W d) := by
    have hs' : Summable (fun a => (μ (terminalFiber d a)).toReal) :=
      ENNReal.summable_toReal (show (∑' a, μ (terminalFiber d a)) ≠ ⊤ by
        rw [← hsum]; exact measure_ne_top _ _)
    convert hs' using 1
    funext a
    exact (terminalFiber_measure_real hμ a).symm
  have ht : (∑' a, mass W d a) = (μ {w | stops d w}).toReal := by
    simp_rw [← terminalFiber_measure_real hμ]
    exact (ENNReal.tsum_toReal_eq (fun a => measure_ne_top μ (terminalFiber d a))).symm.trans
      (congrArg ENNReal.toReal hsum.symm)
  constructor
  · intro h
    have heq : (μ {w | stops d w}).toReal = 1 := ht.symm.trans h.tsum_eq
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), heq, ENNReal.ofReal_one]
  · intro h
    exact (ht.trans (by rw [h,ENNReal.toReal_one])) ▸ hs.hasSum

private theorem restrict_real_univ {A : Type} [MeasurableSpace A] (μ : Measure A) (s : Set A) :
    (μ.restrict s).real Set.univ = μ.real s :=
  congrArg ENNReal.toReal (Measure.restrict_apply_univ s)

theorem transfer_terminal_integral [Fintype Y] {W : X → Y → ℝ}
    {d : Scheme X Y M S} {μ : Measure (Path Y M S)} (hμ : physical W d μ)
    (hstop : ∀ᵐ w ∂μ, stops d w) {f : Path Y M S → ℝ} {g : Atom Y M S → ℝ}
    (hfiber : ∀ a w, w ∈ terminalFiber d a → f w = g a) :
    (Integrable f μ ↔ Summable (fun a => mass W d a * |g a|)) ∧
      (Integrable f μ → (∫ w, f w ∂μ) = avg W d g) := by
  let := hμ.1
  have hsplit : Measure.sum (fun a => μ.restrict (terminalFiber d a)) = μ := by
    rw [← Measure.restrict_iUnion (terminalFiber_disjoint d) (terminalFiber_measurable d),
      iUnion_terminalFiber]
    exact Measure.restrict_eq_self_of_ae_mem hstop
  have hae (a : Atom Y M S) :
      f =ᵐ[μ.restrict (terminalFiber d a)] fun _ => g a :=
    (ae_restrict_mem (terminalFiber_measurable d a)).mono (hfiber a)
  have hnorm (a : Atom Y M S) :
      (∫ w, ‖f w‖ ∂μ.restrict (terminalFiber d a)) = mass W d a * |g a| := by
    rw [integral_congr_ae ((hae a).mono fun w hw => congrArg norm hw), integral_const,
      restrict_real_univ, terminalFiber_measure_real hμ, smul_eq_mul, Real.norm_eq_abs]
  refine ⟨?_, ?_⟩
  · rw [← hsplit, integrable_sum_measure_iff]
    simp_rw [hnorm]
    exact ⟨And.right, fun h => ⟨fun a => (integrable_const (g a)).congr (hae a).symm,h⟩⟩
  · intro hf
    rw [← hsplit] at hf ⊢
    rw [integral_sum_measure hf]
    refine tsum_congr fun a => ?_
    rw [integral_congr_ae (hae a), integral_const, restrict_real_univ,
      terminalFiber_measure_real hμ, smul_eq_mul]

theorem finiteTerminalLaw_proof {X Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Y] (W : X → Y → ℝ) : finiteTerminalLaw W := by
  intro _ hw M S d hM hseed μ hμ
  let := hμ.1
  have hhit : ∀ a w, w ∈ terminalFiber d a → (timeIndex d w : ℝ) = (τ a : ℝ) :=
    fun _ _ h => congrArg (fun n : ℕ => (n : ℝ)) (timeIndex_eq_of_reaches h.1)
  have hnat (a : Atom Y M S) : |(τ a : ℝ)| = (τ a : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hreg : regular W d ↔ (∀ᵐ w ∂μ, stops d w) ∧ Integrable (fun w => (timeIndex d w : ℝ)) μ := by
    constructor
    · intro hd
      have hstop := (hasSum_mass_iff_ae_stops hμ).mp hd.2.2.1
      exact ⟨hstop, (transfer_terminal_integral hμ hstop hhit).1.mpr
        (by simpa only [hnat, integrable] using hd.2.2.2)⟩
    · rintro ⟨hstop,hint⟩
      exact ⟨hM,hseed,(hasSum_mass_iff_ae_stops hμ).mpr hstop,
        by simpa only [hnat, integrable] using
          (transfer_terminal_integral hμ hstop hhit).1.mp hint⟩
  refine ⟨terminalFiber_measure_real hμ, hreg, ?_⟩
  · intro hd
    obtain ⟨hstop, hint⟩ := hreg.mp hd
    refine ⟨((transfer_terminal_integral hμ hstop hhit).2 hint).symm, ?_⟩
    let B : Set (Path Y M S) := {w | decisionAtIndex d w ≠ w.1.2}
    have hmatch : ∀ a w, w ∈ terminalFiber d a → (w ∈ B ↔ estimate d a ≠ msg a) := by
      intro a w h
      have hc := h.2
      change (decisionAtIndex d w ≠ w.1.2) ↔ _
      unfold decisionAtIndex
      rw [timeIndex_eq_of_reaches h.1]
      change (d.dec a.1 (cylinder a.1 w).1.1 (cylinder a.1 w).2 ≠
        (cylinder a.1 w).1.2) ↔ _
      rw [hc]
      rfl
    have hmeas : MeasurableSet (B ∩ {w | stops d w}) := by
      have heq : B ∩ {w | stops d w} = ⋃ a, if estimate d a ≠ msg a then terminalFiber d a else ∅ := by
        ext w
        constructor
        · rintro ⟨hb,⟨n,hn⟩⟩
          let a : Atom Y M S := ⟨n,cylinder n w⟩
          have ha : w ∈ terminalFiber d a := ⟨hn,rfl⟩
          exact Set.mem_iUnion.mpr ⟨a,by simpa only [ite_eq_left ((hmatch a w ha).mp hb)] using ha⟩
        · intro hw
          obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hw
          split_ifs at ha with he
          · exact ⟨(hmatch a w ha).mpr he,⟨a.1,ha.1⟩⟩
          · exact False.elim ha
      rw [heq]
      exact MeasurableSet.iUnion fun a => by split <;> simp [terminalFiber_measurable]
    let f : Path Y M S → ℝ := (B ∩ {w | stops d w}).indicator (fun _ => 1)
    have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hmeas
    have hfg : ∀ a w, w ∈ terminalFiber d a →
        f w = flag (estimate d a ≠ msg a) := by
      intro a w hw
      have hmem : w ∈ B ∩ {w | stops d w} ↔ estimate d a ≠ msg a :=
        ⟨fun h => (hmatch a w hw).mp h.1,fun h => ⟨(hmatch a w hw).mpr h,⟨a.1,hw.1⟩⟩⟩
      simp [f,Set.indicator,flag,hmem]
    have hB : (B ∩ {w | stops d w}) =ᵐ[μ] B :=
      hstop.mono fun w hw => by simp [hw]
    calc
      error W d = ∫ w, f w ∂μ := ((transfer_terminal_integral hμ hstop hfg).2 hf).symm
      _ = μ.real (B ∩ {w | stops d w}) := by
        rw [show f = (B ∩ {w | stops d w}).indicator (fun _ => 1) from rfl,
          integral_indicator hmeas, integral_const, restrict_real_univ, smul_eq_mul, mul_one]
      _ = μ.real B := congrArg ENNReal.toReal (measure_congr hB)

end VLF
