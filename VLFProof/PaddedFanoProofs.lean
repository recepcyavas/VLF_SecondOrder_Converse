module

public import VLFProof.ConcentrationProofs
public import VLFProof.TerminalAverageProofs

/-! The intervening finite decoder entropy of (94), and the entropy
difference of (98). The decoder is the one in the given code. -/
public noncomputable section
open InfoTheory MeasureTheory Real
open scoped Classical
namespace VLF.Padded
variable {X Y : Type} [Fintype Y] {M : ℕ}
variable {W : X → Y → ℝ} {d : Code X Y M}

/-- The finite joint law of the message and the prescribed decision. -/
def decisionJoint (W : X → Y → ℝ) (d : Code X Y M) (z : Fin M × Fin M) :=
  prob W d (fun a => msg a = z.1 ∧ estimate d a = z.2)

def decisionH (W : X → Y → ℝ) (d : Code X Y M) :=
  condEntropy (decisionJoint W d) Prod.fst Prod.snd

theorem decisionJoint_eq (hw : dmc W) (hd : regular W d) (m j : Fin M) :
    decisionJoint W d (m,j) =
      avg W d (fun a => terminal W d a m * flag (estimate d a = j)) := by
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  obtain ⟨_,he,hp⟩ := paddedPosterior_proof W inferInstance hw M d hd
  exact (hp m).2 {a | estimate d a = j} (he (measurableSet_singleton _))

/-- Two ways to average a function of the message and decision. -/
theorem decisionJoint_average (hw : dmc W) (hd : regular W d)
    (f : Fin M × Fin M → ℝ) :
    (∑ z, decisionJoint W d z * f z) =
      avg W d (fun a => ∑ i, terminal W d a i * f (i,estimate d a)) := by
  let G := fun (z : Fin M × Fin M) (a : Atom Y M 3) =>
    mass W d a * (terminal W d a z.1 * flag (estimate d a = z.2)) * f z
  have hG (z : Fin M × Fin M) : Summable (G z) := by
    have h : integrable W d (fun a => terminal W d a z.1 * flag (estimate d a = z.2)) := by
      apply integrable_of_bounded hw.2.2 hd (K := 1)
      intro a
      have hp : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hd _ _ _
      rw [abs_of_nonneg (mul_nonneg (hp.nonneg _) (flag_nonneg _))]
      exact (mul_le_of_le_one_right (hp.nonneg _) (flag_le_one _)).trans (hp.le_one _)
    exact h.mul_right _
  have hz (z : Fin M × Fin M) : decisionJoint W d z * f z = ∑' a, G z a := by
    obtain ⟨m,j⟩ := z
    rw [decisionJoint_eq hw hd, avg, ← tsum_mul_right]
  simp_rw [hz]
  rw [← Summable.tsum_finsetSum (f := G) (fun i _ => hG i)]
  unfold avg
  refine tsum_congr fun a => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [G,flag,mul_ite,ite_mul,mul_assoc]

theorem decisionJoint_isPMF (hw : dmc W) (hd : regular W d) :
    IsPMF (decisionJoint W d) := by
  refine ⟨fun z => (terminal_prob_Icc hw.2.2 hd _).1,?_⟩
  have hs (a : Atom Y M 3) : ∑ i, terminal W d a i = 1 :=
    (rho_isPMF hw.2.2 hd a.1 (seedAt a) a.2.2).sum_eq_one
  simpa only [mul_one,hs,terminal_avg_const hd] using decisionJoint_average hw hd (fun _ => 1)

theorem decisionJoint_error (hw : dmc W) (hd : regular W d) :
    errProb (decisionJoint W d) Prod.fst Prod.snd id = error W d := by
  let f := fun z : Fin M × Fin M => flag (z.2 ≠ z.1)
  have hg (a : Atom Y M 3) : (∑ i, terminal W d a i * f (i,estimate d a)) =
      1 - terminal W d a (estimate d a) := by
    have hs : ∑ i, terminal W d a i = 1 :=
      (rho_isPMF hw.2.2 hd a.1 (seedAt a) a.2.2).sum_eq_one
    have hf (i : Fin M) : f (i,estimate d a) = 1 - flag (estimate d a = i) := by
      by_cases h : estimate d a = i <;> simp [f,flag,h]
    simp_rw [hf,mul_sub,mul_one,Finset.sum_sub_distrib,hs]
    simp [flag,mul_ite]
  have hc : integrable W d (fun _ => 1) := integrable_of_bounded hw.2.2 hd (K := 1) (by simp)
  calc
    _ = ∑ z, decisionJoint W d z * f z := by
      unfold errProb
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z.2 = z.1 <;> simp [f,flag,h]
    _ = _ := by
      rw [decisionJoint_average hw hd]
      simp_rw [hg]
      simpa only [one_mul,error,prob,estimate] using
        (weighted_decoding_error hw.2.2 hd d.dec hc (fun _ _ _ => rfl)).symm

private theorem conditional_cross_entropy {p q : Fin M → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hac : AbsCont p q) : entropy p ≤ -∑ i, p i * log (q i) := by
  have h := relEntropyReal_nonneg hp hq hac
  have he (i : Fin M) : p i * log (p i / q i) = p i * log (p i) - p i * log (q i) := by
    by_cases h0 : p i = 0
    · simp [h0]
    · rw [log_div h0 (fun hq => h0 (hac i hq)),mul_sub]
  unfold relEntropyReal at h
  simp_rw [he,Finset.sum_sub_distrib] at h
  unfold entropy
  linarith

theorem terminalH_le_decisionH (hw : dmc W) (hd : regular W d) :
    terminalH W d ≤ decisionH W d := by
  let J := decisionJoint W d
  have hJ : IsPMF J := decisionJoint_isPMF hw hd
  let Q := condDist J Prod.fst Prod.snd
  let F := fun z : Fin M × Fin M => -log (Q z.2 z.1)
  let G := fun a : Atom Y M 3 => ∑ i, terminal W d a i * F (i,estimate d a)
  have hsum : decisionH W d = avg W d G := by
    unfold decisionH
    rw [condEntropy_eq_expect hJ, ← Finset.sum_neg_distrib]
    simpa only [F,G,Q,J,mul_neg] using decisionJoint_average hw hd F
  have hp (a : Atom Y M 3) : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hd _ _ _
  have hpos (a : Atom Y M 3) (ha : 0 < mass W d a) (i : Fin M)
      (hi : 0 < terminal W d a i) : 0 < J (i,estimate d a) := by
    unfold J
    rw [decisionJoint_eq hw hd]
    have hs : integrable W d (fun b => terminal W d b i * flag (estimate d b = estimate d a)) := by
      apply integrable_of_bounded hw.2.2 hd (K := 1)
      intro b
      rw [abs_of_nonneg (mul_nonneg ((hp b).nonneg _) (flag_nonneg _))]
      exact (mul_le_of_le_one_right ((hp b).nonneg _) (flag_le_one _)).trans ((hp b).le_one _)
    refine lt_of_lt_of_le ?_ (hs.le_tsum a (fun b _ => mul_nonneg (mass_nonneg hw.2.2 hd b)
      (mul_nonneg ((hp b).nonneg _) (flag_nonneg _))))
    simpa [flag] using mul_pos ha hi
  have hle (a : Atom Y M 3) : mass W d a * entropy (terminal W d a) ≤ mass W d a * G a := by
    rcases eq_or_lt_of_le (mass_nonneg hw.2.2 hd a) with h|h
    · rw [← h,zero_mul,zero_mul]
    obtain ⟨i,hi⟩ := exists_pos_of_isPMF (hp a)
    have hq := condDist_isPMF hJ Prod.fst Prod.snd (dist_pos hJ Prod.snd (hpos a h i hi)).ne'
    have hac : AbsCont (terminal W d a) (Q (estimate d a)) := by
      intro m hm
      by_contra hn
      have hpos' := hpos a h m (lt_of_le_of_ne ((hp a).nonneg m) (Ne.symm hn))
      exact (condDist_pos hJ Prod.fst Prod.snd hpos').ne' hm
    apply mul_le_mul_of_nonneg_left _ h.le
    simpa only [G,F,mul_neg,Finset.sum_neg_distrib] using
      conditional_cross_entropy (hp a) hq hac
  have hiH : integrable W d (fun a => entropy (terminal W d a)) := by
    apply integrable_of_bounded hw.2.2 hd (K := log M)
    intro a
    rw [abs_of_nonneg (entropy_nonneg (hp a))]
    simpa using entropy_le_log_card (hp a)
  have hiG : integrable W d G := by
    let K := ∑ z, |F z|
    apply integrable_of_bounded hw.2.2 hd (K := K)
    intro a
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, terminal W d a i * K := by
        refine Finset.sum_congr rfl (fun i _ => abs_mul _ _) |>.trans_le ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_of_nonneg ((hp a).nonneg _)]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun z => |F z|)
          (fun z _ => abs_nonneg _) (Finset.mem_univ _)) ((hp a).nonneg _)
      _ = _ := by rw [← Finset.sum_mul,(hp a).sum_eq_one,one_mul]
  rw [hsum]
  exact Summable.tsum_le_tsum hle hiH hiG

theorem decisionH_fano (hw : dmc W) (hd : regular W d) :
    decisionH W d ≤ binEntropy (error W d) + error W d * width M := by
  have h := fano (decisionJoint_isPMF hw hd) Prod.fst Prod.snd id
  rw [decisionJoint_error hw hd,Fintype.card_fin] at h
  exact h

end VLF.Padded
