module

public import VLFProof.ExtendedStoppingProofs
public import VLFProof.StoppedDriftProofs
public import VLFProof.LocalRegimeProofs
public import Mathlib.Probability.Martingale.Basic

/-! The decoder filtration, the posterior martingale and the conditional identities
in the discussion of (110) and (114). -/
@[expose] public noncomputable section
open InfoTheory MeasureTheory
open scoped Classical
namespace VLF
variable {X Y : Type} [Fintype Y] {M : ℕ}

theorem posterior_mean {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : IsPMF p) (hP : IsChannel P) (i : Fin M) :
    updateAvg p P (fun q => q i) = p i := by
  have ht (y : Y) : posterior p P y i * outDist p P y = p i * P i y := by
    by_cases hy : outDist p P y = 0
    · have hh : p i * P i y ≤ outDist p P y :=
        Finset.single_le_sum (f := fun j => p j * P j y)
          (fun j _ => mul_nonneg (hp.nonneg j) ((hP j).nonneg y)) (Finset.mem_univ i)
      rw [hy] at hh ⊢
      rw [mul_zero]
      exact le_antisymm (mul_nonneg (hp.nonneg _) ((hP i).nonneg _)) hh
    · rw [posterior,ite_eq_right hy,div_mul_cancel₀ _ hy]
  unfold updateAvg expect
  simp_rw [ht,← Finset.mul_sum,(hP i).sum_eq_one,mul_one]

theorem square_change_eq_mean_squared_increment {p : Fin M → ℝ} {P : Fin M → Y → ℝ}
    (hp : IsPMF p) (hP : IsChannel P) :
    change p P square = updateAvg p P (fun q => ∑ i, (q i - p i)^2) := by
  have hq := outDist_isPMF hp hP
  have he (i : Fin M) := posterior_mean hp hP i
  unfold change square updateAvg expect
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := he i
  unfold updateAvg expect at h
  have algebra (y : Y) :
      (posterior p P y i - p i)^2 * outDist p P y =
      (posterior p P y i)^2 * outDist p P y -
      (2*p i)*(posterior p P y i*outDist p P y) + (p i)^2*outDist p P y := by ring
  simp_rw [algebra]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,h,hq.sum_eq_one]
  ring

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable [Fintype X] {W : X → Y → ℝ} {d : Code X Y M} {μ : Measure (Path Y M 3)}

def currentPosterior (W : X → Y → ℝ) (d : Code X Y M) (n : ℕ) (w : Path Y M 3) :=
  rho W d n w.1.1 (cylinder n w).2

theorem adapted_prefix (n : ℕ) (A : Fin 3 → Hist Y n → ℝ) :
    StronglyMeasurable[decoderFiltration Y M 3 n]
      (fun w => A w.1.1 (cylinder n w).2) := by
  apply Measurable.stronglyMeasurable
  intro B _
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨{v | A v.1 v.2 ∈ B},(Set.to_countable _).measurableSet,rfl⟩

/-- Condition a statistic that may depend jointly on the old and new posterior. -/
theorem posterior_update_condExp (hw : dmc W) (hd : regular W d) (hμ : physical W d μ)
    (n : ℕ) (f : (Fin M → ℝ) → (Fin M → ℝ) → ℝ) :
    (fun w => updateAvg (currentPosterior W d n w) (rowsAt W d n w.1.1 (cylinder n w).2)
      (f (currentPosterior W d n w))) =ᵐ[μ]
    μ[fun w => f (currentPosterior W d n w) (currentPosterior W d (n+1) w) |
       decoderFiltration Y M 3 n] := by
  let := hμ.1
  let G := fun u y => updateAvg (rho W d n u y) (rowsAt W d n u y) (f (rho W d n u y))
  let F := fun u (y : Hist Y (n+1)) => f (rho W d n u (Fin.init y)) (rho W d (n+1) u y)
  have hG : Integrable (fun w => G w.1.1 (cylinder n w).2) μ :=
    integrable_prefix_function n (fun a => G a.1.1 a.2)
  have hF : Integrable (fun w => F w.1.1 (cylinder (n+1) w).2) μ :=
    integrable_prefix_function (n+1) (fun a => F a.1.1 a.2)
  refine ae_eq_condExp_of_forall_setIntegral_eq ((decoderFiltration Y M 3).le n)
    hF (fun _ _ _ => hG.integrableOn) ?_ (adapted_prefix n G).aestronglyMeasurable
  intro B hB _
  have hm := (decoderFiltration Y M 3).le n B hB
  obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  let L := fun a : (Fin 3 × Fin M) × Hist Y n => if (a.1.1,a.2) ∈ C then G a.1.1 a.2 else 0
  let R := fun a : (Fin 3 × Fin M) × Hist Y (n+1) =>
    if (a.1.1,Fin.init a.2) ∈ C then F a.1.1 a.2 else 0
  rw [← integral_indicator hm,← integral_indicator hm]
  change (∫ w, L (cylinder n w) ∂μ) = ∫ w, R (cylinder (n+1) w) ∂μ
  rw [physical_prefix_integral hw.2.2 hd.1 hd.2.1 hμ,physical_prefix_integral hw.2.2 hd.1 hd.2.1 hμ]
  have hgroup (k : ℕ) (H : Fin 3 → Hist Y k → ℝ) :
      (∑ q : (Fin 3 × Fin M) × Hist Y k, fbLaw (prior d) W d.enc k q * H q.1.1 q.2) =
        ∑ u, ∑ y, historyMass W d k u y * H u y := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← historyMass_eq_sum]
  unfold L R
  rw [hgroup n (fun u y => if (u,y) ∈ C then G u y else 0),
    hgroup (n+1) (fun u y => if (u,Fin.init y) ∈ C then F u y else 0)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [InfoTheory.sum_snoc n]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : (u,y) ∈ C
  · simp only [Fin.init_snoc,ite_eq_left h,F]
    exact (average_next_posterior hw hd n u y (f (rho W d n u y))).symm
  · simp [Fin.init_snoc,h]

theorem posterior_martingale (hw : dmc W) (hd : regular W d) (hμ : physical W d μ) (i : Fin M) :
    Martingale (fun n w => currentPosterior W d n w i) (decoderFiltration Y M 3) μ := by
  let := hμ.1
  refine martingale_nat (fun n => adapted_prefix n (fun u y => rho W d n u y i))
    (fun n => integrable_prefix_function n (fun a => rho W d n a.1.1 a.2 i)) ?_
  intro n
  refine Filter.EventuallyEq.trans ?_ (posterior_update_condExp hw hd hμ n (fun _ q => q i))
  exact ae_of_all _ fun w => (posterior_mean
    (rho_isPMF hw.2.2 hd n w.1.1 (cylinder n w).2) (fun m => hw.2.2 _) i).symm

theorem posterior_square_conditional (hw : dmc W) (hd : regular W d) (hμ : physical W d μ) (n : ℕ) :
    (fun w => change (currentPosterior W d n w) (rowsAt W d n w.1.1 (cylinder n w).2) square) =ᵐ[μ]
      μ[fun w => ∑ i, (currentPosterior W d (n+1) w i - currentPosterior W d n w i)^2 |
         decoderFiltration Y M 3 n] := by
  refine Filter.EventuallyEq.trans ?_ (posterior_update_condExp hw hd hμ n
    (fun p q => ∑ i, (q i - p i)^2))
  exact ae_of_all _ fun w => square_change_eq_mean_squared_increment
    (rho_isPMF hw.2.2 hd n w.1.1 (cylinder n w).2) (fun m => hw.2.2 _)

theorem drift_conditional (hw : dmc W) (hd : regular W d) (hμ : physical W d μ)
    (n : ℕ) (f : (Fin M → ℝ) → ℝ) :
    (fun w => change (currentPosterior W d n w) (rowsAt W d n w.1.1 (cylinder n w).2) f) =ᵐ[μ]
      μ[fun w => f (currentPosterior W d (n+1) w) - f (currentPosterior W d n w) |
         decoderFiltration Y M 3 n] := by
  refine Filter.EventuallyEq.trans ?_ (posterior_update_condExp hw hd hμ n (fun p q => f q-f p))
  refine ae_of_all _ fun w => ?_
  have hq := outDist_isPMF (rho_isPMF hw.2.2 hd n w.1.1 (cylinder n w).2)
    (show IsChannel (rowsAt W d n w.1.1 (cylinder n w).2) from fun _ => hw.2.2 _)
  unfold change updateAvg expect currentPosterior
  simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hq.sum_eq_one,mul_one]

theorem potential_conditional (hw : mainChannel W) (hE : ejsInput Y)
    (hd : regular W d) (hM : 2 ≤ M) (hμ : physical W d μ) (n : ℕ) :
    μ[fun w => potential (currentPosterior W d (n+1) w) - potential (currentPosterior W d n w) |
      decoderFiltration Y M 3 n] =ᵐ[μ]
      (fun w => gap (currentPosterior W d n w) (rowsAt W d n w.1.1 (cylinder n w).2)) := by
  refine (drift_conditional hw.1 hd hμ n potential).symm.trans (ae_of_all _ fun w => ?_)
  have hp := ((supportFacts_proof W hw.1).2 hw.2.2).2.2 M d hM hd n w.1.1 (cylinder n w).2
  exact (potential_change_eq_gap W hw hE hp (fun i => d.enc n (w.1.1,i) (cylinder n w).2)).1

end VLF
