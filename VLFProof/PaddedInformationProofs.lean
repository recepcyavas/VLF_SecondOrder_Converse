module

public import VLFProof.PaddedPrefixProofs
public import VLFProof.PaddedFanoProofs

import all VLFProof.StoppedDriftProofs
import all VLFProof.PaddedPrefixProofs

/-! Section V-A, (90)–(95) and (98) of v1.7.3. For a finite message and
a countable observation, conditional entropy is the average entropy of
the conditional message law. Conditional information is the corresponding
entropy difference. Both posterior laws below are certified by tests on
every observation event. -/

public noncomputable section
open InfoTheory MeasureTheory Real Filter
open scoped Classical Topology
namespace VLF.Padded
variable {X Y : Type} [Fintype Y] {M : ℕ}
variable {W : X → Y → ℝ} {d : Code X Y M}

/-- H(W | U,Ỹⁿ), using the conditional probability proved in prefixPosterior_test. -/
def prefixH (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) :=
  avg W d (fun a => entropy (prefixPosterior W d n a))

/-- I(W ; Ỹⁿ | U). At n=0 the observation consists only of U. -/
def prefixInfo (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) :=
  prefixH W d 0 - prefixH W d n

/-- I(W ; Ỹ_{n+1} | U,Ỹⁿ). -/
def increment (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) :=
  prefixH W d n - prefixH W d (n+1)

/-- I(W ; Oτ) with the full observation posterior from paddedPosterior_proof. -/
def wholeInfo (W : X → Y → ℝ) (d : Code X Y M) :=
  entropy (uniformPMF (Fin M)) - avg W d (fun a => entropy (terminal W d a))

/-- The one-use information multiplied by the indicator that use n+1 occurs. -/
def activeInfo (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) (a : Atom Y M 3) :=
  if h : n < a.1 then
    mutualInfoOf (prefixPosterior W d n a) (rowsAt W d n (seedAt a) (take h.le a.2.2))
  else 0

omit [Fintype Y] in
theorem wholeInfo_eq (W : X → Y → ℝ) (hd : regular W d) :
    wholeInfo W d = log M - terminalH W d := by
  let _ : Nonempty (Fin M) := ⟨⟨0,hd.1⟩⟩
  unfold wholeInfo terminalH
  rw [entropy_uniformPMF,Fintype.card_fin]

theorem prefixH_zero [Fintype X] (hd : regular W d) : prefixH W d 0 = log M := by
  let _ : Nonempty (Fin M) := ⟨⟨0,hd.1⟩⟩
  have h (a : Atom Y M 3) : prefixPosterior W d 0 a = uniformPMF (Fin M) := by
    rw [prefixPosterior_live (Nat.zero_le a.1),initial_rho hd.1]
  unfold prefixH
  simp_rw [h,entropy_uniformPMF,Fintype.card_fin]
  exact terminal_avg_const hd _

theorem prefixH_limit (hw : dmc W) (hd : regular W d) :
    Tendsto (prefixH W d) atTop (𝓝 (terminalH W d)) := by
  unfold prefixH terminalH avg
  refine tendsto_tsum_of_dominated_convergence (hd.2.2.1.summable.mul_right (log M)) ?_ ?_
  · intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop a.1] with n hn
    rw [prefixPosterior_ended hn]
  · exact Eventually.of_forall fun n a => by
      have hp := prefixPosterior_isPMF hw hd n a
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mass_nonneg hw.2.2 hd a) (entropy_nonneg hp))]
      exact mul_le_mul_of_nonneg_left (by simpa using entropy_le_log_card hp)
        (mass_nonneg hw.2.2 hd a)

theorem prefixInfo_limit [Fintype X] (hw : dmc W) (hd : regular W d) :
    Tendsto (prefixInfo W d) atTop (𝓝 (wholeInfo W d)) := by
  unfold prefixInfo
  rw [prefixH_zero hd,wholeInfo_eq W hd]
  exact tendsto_const_nhds.sub (prefixH_limit hw hd)

omit [Fintype Y] in
theorem prefix_chain (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) :
    (∑ i ∈ Finset.range n, increment W d i) = prefixInfo W d n :=
  Finset.sum_range_sub' (prefixH W d) n

private theorem entropy_integrable (hw : dmc W) (hd : regular W d) (n : ℕ) :
    integrable W d (fun a => entropy (prefixPosterior W d n a)) := by
  apply integrable_of_bounded hw.2.2 hd (K := log M)
  intro a
  have hp := prefixPosterior_isPMF hw hd n a
  rw [abs_of_nonneg (entropy_nonneg hp)]
  simpa using entropy_le_log_card hp

variable [Fintype X]

/-- The finite observation at time zero reveals the seed, but leaves the
message uniform. The full message marginal is the special case B = univ. -/
theorem seed_independent (hw : dmc W) (hd : regular W d) (m : Fin M) (B : Set (Fin 3)) :
    prob W d (fun a => msg a = m ∧ seedAt a ∈ B) =
      uniformPMF (Fin M) m * prob W d (fun a => seedAt a ∈ B) := by
  have h := prefixPosterior_test hw hd 0 m {v | v.1 ∈ B}
  change prob W d (fun a => msg a = m ∧ seedAt a ∈ B) =
    avg W d (fun a => prefixPosterior W d 0 a m * flag (seedAt a ∈ B)) at h
  have h₀ (a : Atom Y M 3) : prefixPosterior W d 0 a = uniformPMF (Fin M) := by
    rw [prefixPosterior_live (Nat.zero_le a.1),initial_rho hd.1]
  simp_rw [h₀] at h
  rw [h,terminal_avg_mul_left]
  rfl

theorem message_marginal (hw : dmc W) (hd : regular W d) :
    (fun m => prob W d (fun a => msg a = m)) = uniformPMF (Fin M) := by
  funext m
  have h := seed_independent hw hd m Set.univ
  have ht : flag True = 1 := by simp [flag]
  simpa only [Set.mem_univ,and_true,prob,ht,terminal_avg_const hd,mul_one] using h

theorem wholeInfo_from_law (hw : dmc W) (hd : regular W d) :
    wholeInfo W d =
      entropy (fun m => prob W d (fun a => msg a = m)) - terminalH W d := by
  rw [message_marginal hw hd]
  rfl

omit [Fintype Y] [Fintype X] in
private theorem pathRho_prefix_eq {w : Path Y M 3} {a : Atom Y M 3}
    (ha : w ∈ terminalFiber d a) {n : ℕ} (h : n ≤ a.1) :
    pathRho W d n w = prefixPosterior W d n a := by
  rw [prefixPosterior_live h]
  unfold pathRho
  rw [← take_cylinder h, show w.1.1 = (cylinder a.1 w).1.1 from rfl,ha.2]
  rfl

/-- Equation (90), with the indicator retained inside the average. -/
theorem increment_eq_active (hw : dmc W) (hd : regular W d) (n : ℕ) :
    increment W d n = avg W d (activeInfo W d n) := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨μ,hμ⟩ := pathExistence_proof W inferInstance hw M 3 d hd.1 hd.2.1
  let _ := hμ.1
  have hs := (hasSum_mass_iff_ae_stops hμ).mp hd.2.2.1
  let F := fun w => pathAlive d n w *
    (entropy (pathRho W d (n+1) w) - entropy (pathRho W d n w))
  let G := fun w => pathAlive d n w * change (pathRho W d n w) (pathRows W d n w) entropy
  have hiF : Integrable F μ := by
    unfold F
    simp_rw [mul_sub]
    exact (integrable_prefix_function (μ := μ) (n+1)
      (fun q => flag (aliveAt d n q.1.1 (Fin.init q.2)) * entropy (rho W d (n+1) q.1.1 q.2))).sub
      (integrable_prefix_function (μ := μ) n
      (fun q => flag (aliveAt d n q.1.1 q.2) * entropy (rho W d n q.1.1 q.2)))
  have hiG : Integrable G μ :=
    integrable_prefix_function n (fun q => flag (aliveAt d n q.1.1 q.2) *
      change (rho W d n q.1.1 q.2) (rowsAt W d n q.1.1 q.2) entropy)
  have hl (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      pathAlive d n w = flag (n < a.1) := by
    have h := aliveAt_iff_lt_timeIndex (d := d) (w := w) ⟨a.1,ha.1⟩ n
    rw [timeIndex_eq_of_reaches ha.1] at h
    exact congrArg flag (propext h)
  have hF (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      F w = entropy (prefixPosterior W d (n+1) a) - entropy (prefixPosterior W d n a) := by
    unfold F
    rw [hl a w ha]
    by_cases h : n < a.1
    · rw [pathRho_prefix_eq ha (Nat.succ_le_of_lt h),pathRho_prefix_eq ha h.le]
      simp [flag,h]
    · have he := le_of_not_gt h
      rw [prefixPosterior_ended he, prefixPosterior_ended (he.trans (Nat.le_succ n))]
      simp [flag,h]
  have hG (a : Atom Y M 3) (w : Path Y M 3) (ha : w ∈ terminalFiber d a) :
      G w = -activeInfo W d n a := by
    unfold G activeInfo
    rw [hl a w ha]
    by_cases h : n < a.1
    · have hp := prefixPosterior_isPMF hw hd n a
      have hrows : pathRows W d n w = rowsAt W d n (seedAt a) (take h.le a.2.2) := by
        unfold pathRows
        rw [← take_cylinder h.le, show w.1.1 = (cylinder a.1 w).1.1 from rfl,ha.2]
        rfl
      rw [dite_eq_left h, pathRho_prefix_eq ha h.le, hrows]
      simp only [flag,ite_eq_left h,one_mul]
      exact neg_eq_iff_eq_neg.mp ((oneStepShannon_proof W hw M _
        (fun i => d.enc n (seedAt a,i) (take h.le a.2.2)) hp).1)
    · simp [flag,h]
  have hev := ((transfer_terminal_integral hμ hs hF).2 hiF).symm.trans
    ((path_step hw hd hμ n entropy).trans ((transfer_terminal_integral hμ hs hG).2 hiG))
  rw [terminal_avg_sub (entropy_integrable hw hd _) (entropy_integrable hw hd _)] at hev
  unfold increment prefixH avg
  unfold avg at hev
  simp_rw [mul_neg,tsum_neg] at hev
  linarith only [hev]

theorem increment_nonneg (hw : dmc W) (hd : regular W d) (n : ℕ) :
    0 ≤ increment W d n := by
  rw [increment_eq_active hw hd]
  apply terminal_avg_nonneg hw.2.2 hd
  intro a
  unfold activeInfo
  split
  · exact mutualInfoOf_nonneg (prefixPosterior_isPMF hw hd n a) (fun _ => hw.2.2 _)
  · exact le_rfl

/-- (92), with actual convergence of the series, and (93). -/
theorem padded_information_chain (hw : dmc W) (hd : regular W d) :
    (∀ n, increment W d n = avg W d (activeInfo W d n)) ∧
    Tendsto (prefixInfo W d) atTop (𝓝 (wholeInfo W d)) ∧
    HasSum (increment W d) (wholeInfo W d) ∧
    wholeInfo W d = ∑' n, increment W d n ∧
    log M - terminalH W d = wholeInfo W d ∧
    wholeInfo W d = accumulated W d mutualInfoOf := by
  have hs : HasSum (increment W d) (wholeInfo W d) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (increment_nonneg hw hd) _).mpr
    simp_rw [prefix_chain]
    exact prefixInfo_limit hw hd
  have he := wholeInfo_eq W hd
  exact ⟨increment_eq_active hw hd,prefixInfo_limit hw hd,hs,hs.tsum_eq.symm,he.symm,
    he.trans (stoppedShannon_proof W hw M d hd).2.1⟩

/-- The three comparisons in (95), preceded by both inequalities in (94). -/
theorem padded_fano_chain (hw : dmc W) {N e : ℝ} (hd : valid W d N e) :
    terminalH W d ≤ decisionH W d ∧
    decisionH W d ≤ binEntropy (error W d) + error W d * width M ∧
    (1-error W d) * log M ≤ wholeInfo W d + binEntropy (error W d) ∧
    wholeInfo W d + binEntropy (error W d) ≤ capacity W * mean W d + binEntropy (error W d) ∧
    capacity W * mean W d + binEntropy (error W d) ≤ capacity W * N + binEntropy (error W d) := by
  have hr := hd.2.2.1
  have h₁ := terminalH_le_decisionH hw hr
  have h₂ := decisionH_fano hw hr
  have he := wholeInfo_eq W hr
  have hM : width M ≤ log M := by
    by_cases hm : M = 1
    · simp [width,hm]
    · have hp : 0 < M := hr.1
      have hlt : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      exact log_le_log (sub_pos.mpr hlt) (sub_le_self _ zero_le_one)
  have herr : 0 ≤ error W d := (terminal_prob_Icc hw.2.2 hr _).1
  let _ := hw.1
  refine ⟨h₁,h₂,?_,?_,add_le_add_left
    (mul_le_mul_of_nonneg_left hd.2.2.2.1 (capacity_nonneg hw.2.2)) _⟩
  · nlinarith only [h₁,h₂,he,mul_le_mul_of_nonneg_left hM herr]
  · have hbound (p : Fin M → ℝ) (hp : IsPMF p) (x : Fin M → X) :
        |mutualInfoOf p (W ∘ x)| ≤ capacity W := by
      obtain ⟨_,_,h0,hmax⟩ := oneStepShannon_proof W hw M p x hp
      simpa only [abs_of_nonneg h0] using hmax
    rw [he,(stoppedShannon_proof W hw M d hr).2.1]
    exact add_le_add_left (accumulated_le_mul_mean hw.2.2 hr hbound) _

/-- Equation (98), including the expectation of the difference on the left. -/
theorem shannon_renyi_difference (hsib : sibsonInput W) (hw : dmc W)
    {p : X → ℝ} (hp : optimal W p) {N e : ℝ} (hd : valid W d N e) (hM : 3 ≤ M) :
    avg W d (fun a => entropy (terminal W d a) - renyi (orderM M) (terminal W d a)) ≤
      bCh W p ^ 2 * N / (4 * width M) + deficit W d := by
  have hr := hd.2.2.1
  have hm : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hwid : 0 < width M := log_pos (by linarith)
  have hs : 0 < 2 / width M := by positivity
  have ha : 1 < orderM M := by unfold orderM; linarith
  have htip (a : Atom Y M 3) : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hr _ _ _
  have hiH : integrable W d (fun a => entropy (terminal W d a)) := by
    apply integrable_of_bounded hw.2.2 hr (K := log M)
    intro a
    rw [abs_of_nonneg (entropy_nonneg (htip a))]
    simpa using entropy_le_log_card (htip a)
  have hiR : integrable W d (fun a => renyi (orderM M) (terminal W d a)) := by
    apply integrable_of_bounded hw.2.2 hr (K := log M)
    intro a
    obtain ⟨h0,h1⟩ := renyi_bounds (htip a) ha
    rwa [abs_of_nonneg h0]
  have hsh := (stoppedShannon_proof W hw M d hr).2.1
  have hdef := deficit_eq_capacity_mean_sub hw hr
  have hmean : 0 ≤ mean W d := terminal_avg_nonneg hw.2.2 hr (fun _ => Nat.cast_nonneg _)
  have hren := (stoppedRenyi_proof W hw M d hr _ ha).trans
    (mul_le_mul_of_nonneg_right (sibsonExcess_proof W hsib hw p hp _ hs) hmean)
  have hex : 2 / width M * bCh W p ^ 2 / 8 * mean W d ≤
      bCh W p ^ 2 * N / (4 * width M) := by
    refine (mul_le_mul_of_nonneg_left hd.2.2.2.1 (by positivity :
      0 ≤ 2 / width M * bCh W p ^ 2 / 8)).trans_eq ?_
    field_simp
    ring
  rw [terminal_avg_sub hiH hiR]
  change terminalH W d - terminalR W d (orderM M) ≤ _
  linarith only [hsh,hdef,hren,hex]

end VLF.Padded
