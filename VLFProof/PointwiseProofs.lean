module

public import VLFProof.Drift
public import VLFProof.CodeProofs
public import InfoTheoryLib.StateChannel.Basic

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem finiteCOne_iff_sameSupport (W : X → Y → ℝ) :
    finiteCOne W ↔ sameSupport W := by
  unfold finiteCOne maxKL sameSupport
  constructor
  · intro h x z
    by_contra hn
    have hb : relEntropy (W x) (W z) ≤ ⨆ a : X, ⨆ b : X, relEntropy (W a) (W b) :=
      (le_iSup (fun b => relEntropy (W x) (W b)) z).trans
        (le_iSup (fun a => ⨆ b : X, relEntropy (W a) (W b)) x)
    rw [relEntropy_eq_top_iff.mpr hn] at hb
    exact (not_lt_of_ge hb) h
  · intro h
    let U : ℝ := ∑ x : X, ∑ z : X, |relEntropyReal (W x) (W z)|
    apply lt_of_le_of_lt (b := (U : EReal)) _ (EReal.coe_lt_top U)
    refine iSup_le fun x => iSup_le fun z => ?_
    rw [relEntropy_of_absCont (h x z), EReal.coe_le_coe_iff]
    exact (le_abs_self _).trans
      ((Finset.single_le_sum (fun i _ => abs_nonneg (relEntropyReal (W x) (W i)))
        (Finset.mem_univ z)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
          abs_nonneg (relEntropyReal (W i) (W j))) (Finset.mem_univ x)))

theorem bayesStep_proof {X Y : Type} [Fintype X] [Fintype Y] (W : X → Y → ℝ) : bayesStep W := by
  intro hw M d hd n u y z
  dsimp only
  intro hpos
  let p := uniformPMF (Fin M)
  let A := outDist p (observation W d n) (u,y)
  let B := outDist p (observation W d (n+1)) (u,Fin.snoc y z)
  change 0 < B at hpos
  let : Nonempty (Fin M) := ⟨⟨0,hd.1⟩⟩
  have hp : IsPMF p := uniformPMF_isPMF
  have ho := observation_isChannel hw.2.2 hd.2.1 n
  have hA : 0 < A := by
    have hAB : B ≤ A := by
      unfold A B outDist
      simp_rw [observation_snoc]
      exact Finset.sum_le_sum fun m _ => by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right
          (mul_nonneg (hp.nonneg _) ((ho _).nonneg _)) ((hw.2.2 _).le_one _)
    exact hpos.trans_le hAB
  have hρ : ∀ m, rho W d n u y m = p m * observation W d n m (u,y) / A := by
    intro m
    exact ite_eq_right hA.ne'
  have hmix : outDist (rho W d n u y) (fun m => W (d.enc n (u,m) y)) z = B / A := by
    unfold B outDist
    simp_rw [hρ, observation_snoc, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hq : 0 < outDist (rho W d n u y) (fun m => W (d.enc n (u,m) y)) z :=
    hmix ▸ div_pos hpos hA
  refine ⟨hq, ?_⟩
  funext m
  have hnext : rho W d (n+1) u (Fin.snoc y z) m =
      p m * observation W d (n+1) m (u,Fin.snoc y z) / B := ite_eq_right hpos.ne'
  rw [hnext]
  conv_rhs => unfold posterior
  rw [ite_eq_right hq.ne', hmix, hρ, observation_snoc]
  change p m * (observation W d n m (u,y) * W (d.enc n (u,m) y) z) / B =
    (p m * observation W d n m (u,y) / A) * W (d.enc n (u,m) y) z / (B / A)
  field_simp

theorem oneStepShannon_proof (W : X → Y → ℝ) : oneStepShannon W := by
  intro hw M p x hp
  dsimp only
  let P := W ∘ x
  have hP : IsChannel P := fun m => hw.2.2 (x m)
  have hJ := jointOf_isPMF hp hP
  refine ⟨?_, mutualInfoOf_eq_sum_relEntropy hp hP, mutualInfoOf_nonneg hp hP,
    mutualInfoOf_comp_le_capacity hp hw.2.2 x⟩
  change -(updateAvg p P entropy - entropy p) = mutualInfoOf p P
  unfold mutualInfoOf
  rw [mutualInfo_eq_entropy_sub_condEntropy hJ, entropyRV, dist_jointOf_fst hP]
  suffices h : condEntropy (jointOf p P) Prod.fst Prod.snd = updateAvg p P entropy by rw [h]; ring
  unfold condEntropy updateAvg expect
  rw [dist_jointOf_snd]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : outDist p P y = 0
  · simp [hy]
  · have hpost : condDist (jointOf p P) Prod.fst Prod.snd y = posterior p P y := by
      funext m
      rw [condDist, dist_pair_snd_fst, dist_jointOf_snd, posterior, ite_eq_right hy]
      rfl
    unfold condEntropyAt
    rw [hpost, mul_comm]

/-- Equation (237) followed by the uniform row bound (238). -/
theorem sibsonExcess_of_rowRenyi (W : X → Y → ℝ) (hsib : sibsonInput W)
    (hmax : sibsonMaximum W) (hrow : rowRenyi W) : sibsonExcess W := by
  intro hw p hp s hs
  let B := capacity W + s * bCh W p ^ 2 / 8
  have hopt := hrow hw p hp s hs
  have hQ := outDist_isPMF hp.1 hw.2.2
  obtain ⟨q,hq,heq⟩ := (hmax hw (1+s) (by linarith)).1
  rw [← heq]
  have hcenter := hsib hw q (outDist p W) hq hQ (fun x => (hopt x).1) s hs
  have hfinite (x : X) := renyiD_toReal s (hopt x).1
  simp_rw [hfinite] at hcenter
  apply hcenter.trans
  let Z := ∑ x, q x * exp (s * renyiDReal s (W x) (outDist p W))
  change log Z / s ≤ B
  have hZ : 0 < Z := by
    have h : ∃ x, 0 < q x := by
      by_contra! hn
      have he : ∀ x, q x = 0 := fun x => le_antisymm (hn x) (hq.nonneg x)
      simpa [he] using hq.sum_eq_one
    obtain ⟨x,hx⟩ := h
    exact (mul_pos hx (exp_pos _)).trans_le
      (Finset.single_le_sum (fun y _ => mul_nonneg (hq.nonneg y) (exp_pos _).le) (Finset.mem_univ x))
  have hZle : Z ≤ exp (s*B) := by
    calc
      Z ≤ ∑ x, q x * exp (s*B) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hopt x).2.2 hs.le)) (hq.nonneg x)
      _ = exp (s*B) := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  apply (div_le_iff₀ hs).mpr
  simpa only [log_exp, mul_comm s B] using log_le_log hZ hZle

end VLF
