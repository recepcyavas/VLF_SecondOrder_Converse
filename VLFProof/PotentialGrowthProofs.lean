module

public import VLFProof.LocalRegimeProofs
public import VLFProof.StoppedDriftProofs

public noncomputable section

open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y] {M : ℕ}

theorem one_sub_posterior_ge_lambda {W : X → Y → ℝ} (hw : IsChannel W)
    {p : Fin M → ℝ} (hp : interior p) (x : Fin M → X) (m : Fin M) (y : Y)
    (hy : 0 < outDist p (W ∘ x) y) :
    lambdaMin W * (1-p m) ≤ 1-posterior p (W ∘ x) y m := by
  let P := W ∘ x
  let q := outDist p P y
  have hl := lambdaMin_output_le_other hw hp x m y
  have hden : 0 < 1-p m := sub_pos.mpr (hp.2 m).2
  have he : other p P m y = (q-p m*P m y)/(1-p m) := rfl
  change lambdaMin W * q ≤ other p P m y at hl
  rw [he] at hl
  have hh := (le_div_iff₀ hden).mp hl
  have hpst : posterior p P y m = (p m * P m y)/q := ite_eq_right hy.ne'
  rw [hpst]
  change lambdaMin W * (1-p m) ≤ 1 - p m * P m y / q
  calc
    _ ≤ (q-p m * P m y)/q := (le_div_iff₀ hy).mpr (by linarith only [hh])
    _ = _ := by rw [sub_div,div_self hy.ne']

theorem posterior_complement_ge_power {W : X → Y → ℝ} (hw : mainChannel W)
    {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d) (n : ℕ) (u : Fin 3)
    (y : Hist Y n) (m : Fin M) :
    lambdaMin W ^ n * (1-1/(M : ℝ)) ≤ 1-rho W d n u y m := by
  obtain ⟨hL,hL1,hint⟩ := (supportFacts_proof W hw.1).2 hw.2.2
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hM' : 0 < (M : ℝ) := by linarith
  have hfallback : ∀ n y, historyMass W d n u y = 0 →
      rho W d n u y m = 1/(M : ℝ) := by
    intro j z hz
    have hh : rho W d j u z m = uniformPMF (Fin M) m := ite_eq_left hz
    simpa only [uniformPMF,Fintype.card_fin] using hh
  induction n with
  | zero => simp [initial_rho hd.1,uniformPMF]
  | succ n ih =>
    let z := Fin.init y
    let b := y (Fin.last n)
    have hy : Fin.snoc z b = y := Fin.snoc_init_self y
    rw [← hy]
    by_cases h : 0 < historyMass W d (n+1) u (Fin.snoc z b)
    · obtain ⟨hq,hb⟩ := (bayesStep_proof W) hw.1 M d hd n u z b h
      have hstep := one_sub_posterior_ge_lambda hw.1.2.2 (hint M d hM hd n u z)
        (fun j => d.enc n (u,j) z) m b hq
      rw [hb]
      calc
        _ = lambdaMin W * (lambdaMin W ^ n * (1-1/(M : ℝ))) := by rw [pow_succ]; ring
        _ ≤ lambdaMin W * (1-rho W d n u z m) := mul_le_mul_of_nonneg_left (ih z) hL.le
        _ ≤ _ := hstep
    · rw [hfallback _ _ (le_antisymm (le_of_not_gt h)
          (historyMass_nonneg hw.1.2.2 hd _ _ _))]
      exact mul_le_of_le_one_left
        (sub_nonneg.mpr ((div_le_one₀ hM').mpr hm.le)) (pow_le_one₀ hL.le hL1)

theorem potential_uniform {M : ℕ} (hM : 2 ≤ M) :
    potential (uniformPMF (Fin M)) = initialL M := by
  letI : Nonempty (Fin M) := ⟨⟨0,by omega⟩⟩
  have hm : (M : ℝ) ≠ 0 := by positivity
  unfold potential initialL
  have hs := (uniformPMF_isPMF (α := Fin M)).sum_eq_one
  have ht (i : Fin M) : uniformPMF (Fin M) i = 1/(M : ℝ) := by
    simp [uniformPMF]
  have he : 1/(1-1/(M : ℝ)) = (M : ℝ)/((M : ℝ)-1) := by
    have hh : (M : ℝ)-1 ≠ 0 := by
      have : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
      linarith
    field_simp
  simp_rw [show ∀ i, log (1/(1-uniformPMF (Fin M) i)) =
    log ((M:ℝ)/((M:ℝ)-1)) by intro i; rw [ht,he]]
  rw [← Finset.sum_mul,hs,one_mul]

theorem potential_history_growth {W : X → Y → ℝ} (hw : mainChannel W)
    {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d) (n : ℕ) (u : Fin 3) (y : Hist Y n) :
    |potential (rho W d n u y)| ≤ initialL M + (-log (lambdaMin W)) * n := by
  let p := rho W d n u y
  have hp := (supportFacts_proof W hw.1).2 hw.2.2 |>.2.2 M d hM hd n u y
  rw [abs_of_nonneg (potential_nonneg hp)]
  obtain ⟨hL,hL1⟩ := lambdaMin_pos_le_one hw.1 hw.2.2
  have hm : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hm' : (0 : ℝ) < M := by linarith
  have hbase : 0 < 1-1/(M : ℝ) := sub_pos.mpr ((div_lt_one₀ hm').mpr hm)
  have hb : 0 < lambdaMin W ^ n * (1-1/(M : ℝ)) := mul_pos (pow_pos hL _) hbase
  have he : 1/(1-1/(M : ℝ)) = (M : ℝ)/((M : ℝ)-1) := by
    field_simp
  have hlog (i : Fin M) :
      log (1/(1-p i)) ≤ initialL M + (-log (lambdaMin W)) * n := by
    have hi := log_le_log hb (posterior_complement_ge_power hw hM hd n u y i)
    change log (lambdaMin W ^ n * (1-1/(M : ℝ))) ≤ log (1-p i) at hi
    rw [log_mul (pow_pos hL _).ne' hbase.ne',log_pow] at hi
    have hh := congrArg log he
    rw [log_div (by norm_num) hbase.ne',log_one,zero_sub] at hh
    rw [log_div (by norm_num) (sub_pos.mpr (hp.2 i).2).ne',log_one,zero_sub]
    unfold initialL
    linarith only [hi,hh]
  unfold potential
  calc
    _ ≤ ∑ i, p i * (initialL M + (-log (lambdaMin W)) * n) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hlog i) (hp.1.nonneg i)
    _ = _ := by rw [← Finset.sum_mul,hp.1.sum_eq_one,one_mul]

theorem stopped_potential_identity {W : X → Y → ℝ} (hw : mainChannel W) (hEJS : ejsInput Y)
    {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d) :
    integrable W d (fun a => potential (terminal W d a)) ∧
      terminalL W d - initialL M = accumulated W d gap := by
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hc1 := capacity_lt_cOne hw.1 hw.2.1 hw.2.2
  obtain ⟨hLam,hLam1,hint⟩ := (supportFacts_proof W hw.1).2 hw.2.2
  have hchange (n : ℕ) (u : Fin 3) (y : Hist Y n) :
      change (rho W d n u y) (rowsAt W d n u y) potential =
        gap (rho W d n u y) (rowsAt W d n u y) :=
    (potential_change_eq_gap W hw hEJS (hint M d hM hd n u y) _).1
  have hbounded (n : ℕ) (u : Fin 3) (y : Hist Y n) :
      |change (rho W d n u y) (rowsAt W d n u y) potential| ≤ cOne W := by
    let p := rho W d n u y
    let x := fun i => d.enc n (u,i) y
    have hp := hint M d hM hd n u y
    have ⟨_,hg⟩ := potential_change_eq_gap W hw hEJS hp x
    rw [hchange]
    change |gap p (W ∘ x)| ≤ cOne W
    rw [abs_of_nonneg hg]
    exact (sub_le_self _ (mutualInfoOf_nonneg hp.1 (fun i => hw.1.2.2 (x i)))).trans
      (ejs_le_cOne W hw hp x)
  obtain ⟨hintL,hL⟩ := stopped_posterior_drift_of_growth hw.1 hd potential
    (L := -log (lambdaMin W)) (J := cOne W)
    (neg_nonneg.mpr (log_nonpos hLam.le hLam1)) (hw.2.1.trans hc1).le
    (potential_history_growth hw hM hd) hbounded
  rw [potential_uniform hM] at hL
  refine ⟨hintL,hL.trans ?_⟩
  unfold accumulated avg
  refine tsum_congr fun a => congrArg (mass W d a * ·) ?_
  exact Finset.sum_congr rfl fun i _ => hchange i.val (seedAt a) (take i.isLt.le a.2.2)

end VLF
