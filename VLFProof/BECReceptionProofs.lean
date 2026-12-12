module

public import VLFProof.BECMeasureSpaceProofs
public import VLFProof.StoppedDriftProofs
public import VLFProof.TerminalAverageProofs

public noncomputable section
open InfoTheory InfoTheory.CoverThomas MeasureTheory Filter
open scoped Classical Topology
namespace VLF.BEC

variable {M : ℕ}
open scoped VLF.BEC

theorem received_length_le {n : ℕ} (y : Hist Erased n) : (received y).length ≤ n := by
  unfold received
  exact (List.length_filterMap_le id (List.ofFn y)).trans_eq (List.length_ofFn)

theorem reception_count_eq {n : ℕ} (y : Hist Erased n) :
    ((received y).length : ℝ) = ∑ i : Fin n, flag ((y i).isSome = true) := by
  induction n with
  | zero => simp [received]
  | succ n ih =>
    unfold received
    rw [List.ofFn_succ',List.concat_eq_append,List.filterMap_append,List.length_append,Nat.cast_add,
      Fin.sum_univ_castSucc]
    change ((received (Fin.init y)).length : ℝ)+_ = _
    rw [ih]
    cases y (Fin.last n) <;> simp [flag,Fin.init] <;> rfl

@[expose] def stopReceived (d : Code Bool Erased M) (w : Path Erased M 3) : ℝ :=
  (received (cylinder (timeIndex d w) w).2).length

theorem stopReceived_integral {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    {d : Code Bool Erased M} (hd : regular (bec δ) d) {μ : Measure (Path Erased M 3)}
    (hμ : physical (bec δ) d μ) (hstop : ∀ᵐ w ∂μ, stops d w) :
    Integrable (stopReceived d) μ ∧ (∫ w, stopReceived d w ∂μ) = receivedMean δ d := by
  have hfiber (a : Atom Erased M 3) (w : Path Erased M 3) (hw : w ∈ terminalFiber d a) :
      stopReceived d w = ((received a.2.2).length : ℝ) := by
    obtain ⟨hr,hc⟩ := hw
    unfold stopReceived
    rw [timeIndex_eq_of_reaches hr,hc]
  have ht := transfer_terminal_integral hμ hstop hfiber
  have hI := ht.1.mpr (integrable_of_time_bound (bec_isChannel hδ.1 hδ.2.le) hd
    (K := 1) (fun a => by
      rw [abs_abs,abs_of_nonneg (Nat.cast_nonneg _),mul_one]
      exact_mod_cast received_length_le a.2.2))
  exact ⟨hI,ht.2 hI⟩

private theorem reception_step {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1) {d : Code Bool Erased M}
    (hd : regular (bec δ) d) {μ : Measure (Path Erased M 3)} (hμ : physical (bec δ) d μ) (n : ℕ) :
    (∫ w, pathAlive d n w * flag ((w.2 n).isSome = true) ∂μ) =
      (1-δ) * ∫ w, pathAlive d n w ∂μ := by
  let A := fun (u : Fin 3) (y : Hist Erased n) => flag (aliveAt d n u y)
  let H := fun (a : (Fin 3 × Fin M) × Hist Erased n) => A a.1.1 a.2
  let G := fun (a : (Fin 3 × Fin M) × Hist Erased (n+1)) =>
    A a.1.1 (Fin.init a.2) * flag ((a.2 (Fin.last n)).isSome = true)
  change (∫ w, G (cylinder (n+1) w) ∂μ) = (1-δ)*∫ w, H (cylinder n w) ∂μ
  have hw := bec_isChannel hδ.1 hδ.2.le
  rw [physical_prefix_integral hw hd.1 hd.2.1 hμ,physical_prefix_integral hw hd.1 hd.2.1 hμ]
  simp only [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [InfoTheory.sum_snoc n,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [G,H,Fin.init_snoc,Fin.snoc_last,fbLaw_snoc]
  simp_rw [mul_mul_mul_comm (fbLaw _ _ _ n ((u,m),y))]
  rw [← Finset.mul_sum]
  have he (x : Bool) : (∑ z : Erased, bec δ x z * flag (z.isSome = true)) = 1-δ := by
    cases x <;> simp [Fintype.sum_option,Fintype.sum_bool,bec,flag]
  rw [he]
  ring

/-- A sum stopped at the first halt is the limit of its deterministic truncations. -/
private theorem tendsto_truncated_integral {d : Code Bool Erased M}
    {μ : Measure (Path Erased M 3)} (hstop : ∀ᵐ w ∂μ, stops d w)
    (hTime : Integrable (fun w => (timeIndex d w : ℝ)) μ)
    (f : ℕ → Path Erased M 3 → ℝ) (hfm : ∀ n, Integrable (fun w => pathAlive d n w*f n w) μ)
    (hb : ∀ n w, f n w ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => ∫ w, ∑ i ∈ Finset.range k, pathAlive d i w*f i w ∂μ) atTop
      (𝓝 (∫ w, ∑ i ∈ Finset.range (timeIndex d w), f i w ∂μ)) := by
  have hclip (w : Path Erased M 3) (hs : stops d w) (k : ℕ) :
      ∑ i ∈ Finset.range k, pathAlive d i w*f i w =
        ∑ i ∈ Finset.range (min k (timeIndex d w)), f i w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,pathAlive,aliveAt_iff_lt_timeIndex hs]
      by_cases h : k < timeIndex d w
      · simp [flag,h,min_eq_left h.le,min_eq_left (show k+1 ≤ timeIndex d w from h),
          Finset.sum_range_succ]
      · have hn : timeIndex d w ≤ k := le_of_not_gt h
        simp [flag,h,min_eq_right hn,min_eq_right (hn.trans (Nat.le_succ k))]
  apply tendsto_integral_of_dominated_convergence (fun w => (timeIndex d w : ℝ))
  · intro k
    exact (integrable_finsetSum _ (fun i _ => hfm i)).aestronglyMeasurable
  · exact hTime
  · intro k
    filter_upwards [hstop] with w hw
    rw [hclip w hw k,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun i _ => (hb i w).1))]
    calc
      _ ≤ ∑ _ ∈ Finset.range (min k (timeIndex d w)), (1:ℝ) := Finset.sum_le_sum (fun i _ => (hb i w).2)
      _ ≤ _ := by simpa using (Nat.cast_le.mpr (min_le_right k (timeIndex d w)) :
        ((min k (timeIndex d w) : ℕ) : ℝ) ≤ (timeIndex d w : ℝ))
  · filter_upwards [hstop] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (timeIndex d w)] with k hk
    rw [hclip w hw k,min_eq_right hk]

/-- Equation (193), obtained by summing the memoryless reception probabilities over uses. -/
theorem receivedMean_eq {δ : ℝ} (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    {d : Code Bool Erased M} (hd : regular (bec δ) d) :
    receivedMean δ d = (1-δ)*mean (bec δ) d := by
  have hw : dmc (bec δ) := ⟨inferInstance,inferInstance,bec_isChannel hδ.1 hδ.2.le⟩
  obtain ⟨μ,hμ⟩ := pathExistence_proof (bec δ) inferInstance hw M 3 d hd.1 hd.2.1
  letI := hμ.1
  have hLaw := finiteTerminalLaw_proof (bec δ) inferInstance hw M 3 d hd.1 hd.2.1 μ hμ
  obtain ⟨hstop,hTime⟩ := hLaw.2.1.mp hd
  let j (n : ℕ) (w : Path Erased M 3) := flag ((w.2 n).isSome = true)
  have ha (n : ℕ) : Integrable (pathAlive d n) μ :=
    integrable_prefix_function n (fun a => flag (aliveAt d n a.1.1 a.2))
  have hj (n : ℕ) : Integrable (fun w => pathAlive d n w*j n w) μ :=
    integrable_prefix_function (n+1) (fun a => flag (aliveAt d n a.1.1 (Fin.init a.2)) *
      flag ((a.2 (Fin.last n)).isSome = true))
  have hr := tendsto_truncated_integral hstop hTime j hj (fun n w => ⟨flag_nonneg _,flag_le_one _⟩)
  have ht := tendsto_truncated_integral hstop hTime (fun _ _ => 1)
    (fun n => by simpa only [mul_one] using ha n) (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  have he (k : ℕ) : (∫ w, ∑ i ∈ Finset.range k, pathAlive d i w*j i w ∂μ) =
      (1-δ)*(∫ w, ∑ i ∈ Finset.range k, pathAlive d i w*1 ∂μ) := by
    rw [integral_finsetSum _ (fun i _ => hj i),integral_finsetSum _ (fun i _ => by simpa using ha i),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [mul_one]
      exact reception_step hδ hd hμ i
  have hh := tendsto_nhds_unique hr ((ht.const_mul (1-δ)).congr fun k => (he k).symm)
  have hR (w : Path Erased M 3) : ∑ i ∈ Finset.range (timeIndex d w), j i w = stopReceived d w := by
    rw [← Fin.sum_univ_eq_sum_range,stopReceived,reception_count_eq]
    rfl
  simp only [hR,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hh
  rw [(stopReceived_integral hδ hd hμ hstop).2,← (hLaw.2.2 hd).1] at hh
  exact hh

end VLF.BEC
