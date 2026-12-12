module

public import VLFProof.RenyiProofs
public import Mathlib.Probability.Moments.SubGaussian

public noncomputable section

open InfoTheory MeasureTheory ProbabilityTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem row_density_interval {W : X → Y → ℝ} (hw : IsChannel W) (p : X → ℝ) (x : X) :
    ∃ l u : ℝ, l ≤ u ∧ u-l ≤ bCh W p ∧
      ∀ y, 0 < W x y → density W p x y ∈ Set.Icc l u := by
  let S := Finset.univ.filter (fun y => 0 < W x y)
  have hS : S.Nonempty := by
    obtain ⟨y,hy⟩ := exists_pos_of_isPMF (hw x)
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
  obtain ⟨lo,hlo,hl⟩ := Finset.exists_min_image S (density W p x) hS
  obtain ⟨hi,hhi,hu⟩ := Finset.exists_max_image S (density W p x) hS
  have hb : BddAbove {b : ℝ | ∃ x y z, 0 < W x y ∧ 0 < W x z ∧
      b = density W p x y - density W p x z} := by
    apply Set.Finite.bddAbove
    apply (Set.finite_range (fun t : X × Y × Y =>
      density W p t.1 t.2.1 - density W p t.1 t.2.2)).subset
    rintro b ⟨x,y,z,_,_,rfl⟩
    exact ⟨(x,y,z),rfl⟩
  exact ⟨density W p x lo,density W p x hi, hl _ hhi,
    le_csSup hb ⟨x,hi,lo,(Finset.mem_filter.mp hhi).2,(Finset.mem_filter.mp hlo).2,rfl⟩,
    fun y hy => ⟨hl _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩),
      hu _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩⟩

/-- Hoeffding's lemma in the finite row law, expressed as a log moment bound. -/
theorem row_log_moment_le {W : X → Y → ℝ} (hw : dmc W) {p : X → ℝ} (hp : optimal W p)
    (x : X) (s : ℝ) (hs : 0 < s) :
    log (expect (W x) (fun y => exp (s * density W p x y))) / s ≤
      capacity W + s * bCh W p ^ 2 / 8 := by
  letI : MeasurableSpace Y := ⊤
  letI : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  let ν := finiteLaw (W x) (hw.2.2 x)
  let V := density W p x
  letI : IsProbabilityMeasure ν := finiteLaw_probability _ _
  obtain ⟨l,u,hlu,hb,hr⟩ := row_density_interval hw.2.2 p x
  have hae : ∀ᵐ y ∂ν, V y ∈ Set.Icc l u :=
    (finiteLaw_ae_support (hw.2.2 x)).mono hr
  have hsg := hasSubgaussianMGF_of_mem_Icc (measurable_of_countable V).aemeasurable hae
  have hμ : (∫ y, V y ∂ν) = relEntropyReal (W x) (outDist p W) :=
    finiteLaw_integral (hw.2.2 x) V
  have hmgf : mgf V ν s = expect (W x) (fun y => exp (s * V y)) := by
    unfold mgf expect
    rw [finiteLaw_integral]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hpos : 0 < mgf V ν s := by
    rw [hmgf]
    unfold expect
    obtain ⟨y,hy⟩ := exists_pos_of_isPMF (hw.2.2 x)
    exact (mul_pos (exp_pos _) hy).trans_le
      (Finset.single_le_sum (fun z _ => mul_nonneg (exp_pos _).le ((hw.2.2 x).nonneg z))
        (Finset.mem_univ y))
  have h := hsg.mgf_le s
  rw [show (fun y => V y - ∫ z, V z ∂ν) = (fun y => V y + -(∫ z, V z ∂ν)) from
    funext fun _ => sub_eq_add_neg _ _, mgf_add_const] at h
  have hlog := log_le_log (mul_pos hpos (exp_pos _)) h
  rw [log_mul hpos.ne' (exp_pos _).ne',log_exp,log_exp] at hlog
  have hnorm : ‖u-l‖ = u-l := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hlu)]
  push_cast at hlog
  rw [hnorm] at hlog
  have hsq : (u-l)^2 ≤ bCh W p ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr hlu) hb _
  have hsq' := mul_le_mul_of_nonneg_right hsq (sq_nonneg s)
  have hc := (relEntropy_le_capacity hp.1 hw.2.2 hp.2 x).2
  have hmean := mul_le_mul_of_nonneg_left (hμ.symm ▸ hc) hs.le
  rw [← hmgf]
  apply (div_le_iff₀ hs).mpr
  nlinarith only [hlog,hsq',hmean]

theorem rowRenyi_proof (W : X → Y → ℝ) : rowRenyi W := by
  intro hw p hp s hs x
  let q := outDist p W
  have hac : AbsCont (W x) q := (relEntropy_le_capacity hp.1 hw.2.2 hp.2 x).1
  have hq := outDist_isPMF hp.1 hw.2.2
  have he : renyiDReal s (W x) q = log (expect (W x) (fun y => exp (s * density W p x y))) / s := by
    unfold renyiDReal expect
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : 0 < W x y
    · have hq' : 0 < q y := lt_of_le_of_ne (hq.nonneg y) (fun hh => h.ne' (hac y hh.symm))
      rw [ite_eq_left hq', rpow_def_of_pos h, rpow_def_of_pos hq', ← exp_add]
      unfold density
      change exp (log (W x y) * (1+s) + log (q y) * (-s)) =
        exp (s * log (W x y / q y)) * W x y
      rw [log_div h.ne' hq'.ne', ← exp_log h, ← exp_add]
      congr 1
      rw [log_exp]
      ring
    · have hz := le_antisymm (le_of_not_gt h) ((hw.2.2 x).nonneg y)
      simp [hz, zero_rpow (by linarith : 1+s ≠ 0)]
  exact ⟨hac,he, he ▸ row_log_moment_le hw hp x s hs⟩

theorem sibsonExcess_proof (W : X → Y → ℝ) (h : sibsonInput W) : sibsonExcess W :=
  sibsonExcess_of_rowRenyi W h (sibsonMaximum_proof W) (rowRenyi_proof W)

end VLF
