module

public import VLFProof.BECPathwiseProofs
public import VLFProof.BECMaskProofs
public import VLFProof.BECReceptionProofs
public import Mathlib.MeasureTheory.Integral.Prod

public noncomputable section
open InfoTheory InfoTheory.CoverThomas MeasureTheory
open scoped Classical ENNReal
namespace VLF.BEC

variable {M : ℕ}
open scoped VLF.BEC

/-- Averaging over the actual message is the uniform average of its counterfactual values. -/
private theorem coupled_average {d : Code Bool Erased M} {f : Path Erased M 3 → ℝ}
    {ν : Measure (Environment 3)} [IsProbabilityMeasure ν] (hM : 0 < M)
    (hf : Integrable f (((messageMeasure M hM).prod ν).map (coupledPath d))) :
    Integrable (fun a => (∑ m, f (coupledPath d (m,a)))/(M:ℝ)) ν ∧
      (∫ w, f w ∂((messageMeasure M hM).prod ν).map (coupledPath d)) =
        ∫ a, (∑ m, f (coupledPath d (m,a)))/(M:ℝ) ∂ν := by
  have hg := hf.comp_aemeasurable (coupledPath_measurable d).aemeasurable
  have hsum (a : Environment 3) : (∫ m, f (coupledPath d (m,a)) ∂messageMeasure M hM) =
      (∑ m, f (coupledPath d (m,a)))/(M:ℝ) := by
    rw [integral_fintype (integrable_finite_domain _ _)]
    simp only [Measure.real_def,messageMeasure_singleton hM,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(M:ℝ)),smul_eq_mul,← Finset.mul_sum]
    ring
  refine ⟨hg.integral_prod_right.congr (ae_of_all _ hsum),?_⟩
  rw [integral_map (coupledPath_measurable d).aemeasurable hf.aestronglyMeasurable]
  change (∫ a, (f ∘ coupledPath d) a ∂(messageMeasure M hM).prod ν) = _
  rw [integral_prod_symm _ hg]
  exact integral_congr_ae (ae_of_all _ hsum)

private theorem coupled_all_stop {d : Code Bool Erased M} {ν : Measure (Environment 3)}
    [IsProbabilityMeasure ν] (hM : 0 < M)
    (hstop : ∀ᵐ w ∂((messageMeasure M hM).prod ν).map (coupledPath d), stops d w) :
    ∀ᵐ a ∂ν, ∀ m, stops d (coupledPath d (m,a)) := by
  have hm : MeasurableSet {w : Path Erased M 3 | stops d w} := by
    rw [← iUnion_terminalFiber]
    exact MeasurableSet.iUnion (terminalFiber_measurable d)
  have h := (ae_map_iff (coupledPath_measurable d).aemeasurable hm).mp hstop
  have hEach := (Measure.ae_prod_iff_ae_ae (μ := messageMeasure M hM) (ν := ν)
    (hm.preimage (coupledPath_measurable d))).mp h
  apply ae_all_iff.mpr
  intro m
  by_contra hn
  have hz : messageMeasure M hM {m} = 0 :=
    measure_mono_null (fun i hi => by
      have he : i=m := Set.mem_singleton_iff.mp hi
      subst i
      exact hn) (ae_iff.mp hEach)
  rw [messageMeasure_singleton hM,ENNReal.ofReal_eq_zero] at hz
  exact (not_le_of_gt (by positivity : 0 < 1/(M:ℝ))) hz

private theorem success_integral {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    {d : Code Bool Erased M} (hd : regular (bec δ) d) {μ : Measure (Path Erased M 3)}
    (hμ : physical (bec δ) d μ) (hstop : ∀ᵐ w ∂μ, stops d w) :
    Integrable (fun w => flag (decisionAtIndex d w = w.1.2)) μ ∧
      (∫ w, flag (decisionAtIndex d w = w.1.2) ∂μ) = 1-error (bec δ) d := by
  have hw := bec_isChannel hδ.1 hδ.2.le
  have hfiber (a : Atom Erased M 3) (w : Path Erased M 3) (ha : w ∈ terminalFiber d a) :
      flag (decisionAtIndex d w = w.1.2) = flag (estimate d a = msg a) := by
    unfold decisionAtIndex
    rw [timeIndex_eq_of_reaches ha.1]
    change flag (d.dec a.1 (cylinder a.1 w).1.1 (cylinder a.1 w).2 = (cylinder a.1 w).1.2) = _
    rw [ha.2]
    rfl
  have h := transfer_terminal_integral hμ hstop hfiber
  have hi := h.1.mpr (integrable_of_bounded hw hd (K := 1) (fun a => by
    rw [abs_abs,abs_of_nonneg (flag_nonneg _)]
    exact flag_le_one _))
  refine ⟨hi,(h.2 hi).trans ?_⟩
  have hcompl := terminal_prob_compl hw hd (fun a => estimate d a ≠ msg a)
  simpa only [prob,not_not,error] using hcompl

/-- The pathwise prefix-length inequality survives averaging over the independent reception
mask and seed. -/
theorem receivedMean_lower {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1) {d : Code Bool Erased M}
    (hM : 2 ≤ M) (hd : regular (bec δ) d) :
    transmit M (error (bec δ) d) * ell M ≤ receivedMean δ d := by
  let ν := environmentMeasure δ hδ d hd.2.1
  let μ := ((messageMeasure M hd.1).prod ν).map (coupledPath d)
  have hμ : physical (bec δ) d μ := coupled_physical hδ hd.1 hd.2.1
  have hstop := (hasSum_mass_iff_ae_stops hμ).mp hd.2.2.1
  let g := fun (w : Path Erased M 3) => flag (decisionAtIndex d w = w.1.2)
  obtain ⟨hg,hG⟩ := success_integral hδ hd hμ hstop
  obtain ⟨hrec,hR⟩ := stopReceived_integral hδ hd hμ hstop
  let G (a : Environment 3) := (∑ m, g (coupledPath d (m,a)))/(M:ℝ)
  let L (a : Environment 3) := (∑ m, stopReceived d (coupledPath d (m,a)))/(M:ℝ)
  have hAg : Integrable G ν ∧ (∫ a, G a ∂ν) = 1-error (bec δ) d := by
    obtain ⟨h1,h2⟩ := coupled_average hd.1 hg
    exact ⟨h1,h2.symm.trans hG⟩
  have hAl : Integrable L ν ∧ (∫ a, L a ∂ν) = receivedMean δ d := by
    obtain ⟨h1,h2⟩ := coupled_average hd.1 hrec
    exact ⟨h1,h2.symm.trans hR⟩
  have hm : (0:ℝ) < M := by exact_mod_cast hd.1
  have hm1 : (0:ℝ) < M-1 := by
    have h : (2:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  let B (a : Environment 3) := ((M:ℝ)*G a-1)/((M:ℝ)-1)*ell M
  have hpath : ∀ᵐ a ∂ν, B a ≤ L a := by
    filter_upwards [coupled_all_stop hd.1 hstop] with a ha
    let w (m : Fin M) := coupledPath d (m,a)
    let n (m : Fin M) := timeIndex d (w m)
    let y (m : Fin M) := (cylinder (n m) (w m)).2
    have hRun (m : Fin M) : follows d a.1 a.2 m (n m) (y m) := by
      obtain ⟨j,hj⟩ := ha m
      have hhit := timeIndex_eq_of_reaches hj
      exact coupled_follows d (m,a) (n m) (by
        change timeIndex d (w m) = j at hhit
        simpa only [n,hhit] using hj)
    let t (m : Fin M) := received (y m)
    let K := countWords t
    obtain ⟨hp,_,hc⟩ := counterfactualPrefix_proof M d a.1 a.2 n y hRun
    have hL := (pathwiseLength_proof M hM t hp).1
    change ((K:ℝ)-1)/((M:ℝ)-1)*ell M ≤ L a at hL
    have hcount : (∑ m, g (w m)) ≤ (K:ℝ) := by
      have he : (∑ m, g (w m)) = ((Finset.univ.filter (fun m => d.dec (n m) a.1 (y m) = m)).card : ℝ) := by
        simp only [g,w,decisionAtIndex]
        change (∑ m : Fin M, flag (d.dec (n m) a.1 (y m) = m)) = _
        rw [Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun m _ => by
          by_cases h : d.dec (n m) a.1 (y m) = m <;> simp [flag,h]
      rw [he]
      exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (sub_le_sub_right ?_ 1) hm1.le) (receiveLength_nonneg hM)).trans hL
    change (M:ℝ)*((∑ m, g (w m))/(M:ℝ)) ≤ K
    rw [mul_comm (M:ℝ),div_mul_cancel₀ _ hm.ne']
    exact hcount
  have hB : Integrable B ν :=
    (((hAg.1.const_mul (M:ℝ)).sub (integrable_const 1)).div_const _).mul_const _
  have hBound := integral_mono_ae hB hAl.1 hpath
  have hEquiv : (∫ a, B a ∂ν) = transmit M (error (bec δ) d)*ell M := by
    unfold B
    rw [integral_mul_const,integral_div,integral_sub (hAg.1.const_mul _) (integrable_const 1),
      integral_const_mul,hAg.2,integral_const]
    simp [transmit]
  rwa [hEquiv,hAl.2] at hBound

theorem stoppedCount_proof : stoppedCount := by
  intro M hM δ hδ d hd
  exact ⟨receivedMean_eq hδ hd,receivedMean_lower hδ hM hd⟩

end VLF.BEC
