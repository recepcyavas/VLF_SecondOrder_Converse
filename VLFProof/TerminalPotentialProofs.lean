module

public import VLFProof.StoppedRegimeProofs
public import VLFProof.ScalarProofs

public noncomputable section
open InfoTheory MeasureTheory Real
open scoped Classical ENNReal
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

local instance {M : ℕ} : MeasurableSpace (Atom Y M 3) := ⊤
local instance {M : ℕ} : MeasurableSingletonClass (Atom Y M 3) := ⟨fun _ => trivial⟩

theorem risk_mem_Ioo_of_finiteCOne {W : X → Y → ℝ} (hw : dmc W) (hf : finiteCOne W)
    {M : ℕ} {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d) (a : Atom Y M 3) :
    risk W d a ∈ Set.Ioo (0 : ℝ) 1 := by
  let p := terminal W d a
  have hp : interior p := (supportFacts_proof W hw).2 hf |>.2.2 M d hM hd a.1 (seedAt a) a.2.2
  obtain ⟨i,_⟩ := exists_pos_of_isPMF hp.1
  let m := chooseMAP p i
  have hm : p m = peak p := (isLeast_chooseMAP (p := p) i).1
  change 1-peak p ∈ Set.Ioo (0 : ℝ) 1
  rw [← hm]
  exact ⟨sub_pos.mpr (hp.2 m).2, sub_lt_self _ (hp.2 m).1⟩

theorem polarMoment_pos {W : X → Y → ℝ} (hw : mainChannel W)
    {M : ℕ} {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d) :
    0 < polarMoment W d := by
  let Z := risk W d
  have hZ (a : Atom Y M 3) := risk_mem_Ioo_of_finiteCOne hw.1 hw.2.2 hM hd a
  have hs : integrable W d (fun a => Z a*(1-Z a)) := by
    apply integrable_of_bounded hw.1.2.2 hd (K := 1)
    intro a
    have ha := hZ a
    rw [abs_of_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le))]
    exact (mul_le_of_le_one_right ha.1.le (by linarith [ha.1])).trans ha.2.le
  obtain ⟨a,ha⟩ : ∃ a, 0 < mass W d a := by
    by_contra! hn
    have hzero : ∀ a : Atom Y M 3, mass W d a = 0 :=
      fun a => le_antisymm (hn a) (mass_nonneg hw.1.2.2 hd a)
    simpa only [hzero,tsum_zero,zero_ne_one] using hd.2.2.1.tsum_eq
  have hn (b : Atom Y M 3) : 0 ≤ mass W d b * (Z b*(1-Z b)) :=
    mul_nonneg (mass_nonneg hw.1.2.2 hd b)
      (mul_nonneg (hZ b).1.le (sub_nonneg.mpr (hZ b).2.le))
  exact (mul_pos ha (mul_pos (hZ a).1 (sub_pos.mpr (hZ a).2))).trans_le (hs.le_tsum a fun j _ => hn j)

private theorem negative_log_tangent {z e : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (he : 0 < e) :
    (1-e)*log (1/e) + (log e + 1 - 1/e)*(z-e) ≤ (1-z)*log (1/z) := by
  have hh := log_le_sub_one_of_pos (div_pos hz he)
  rw [log_div hz.ne' he.ne'] at hh
  have h := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hz')
  have hpos : 0 ≤ (z-e)^2/e := div_nonneg (sq_nonneg _) he.le
  simp only [one_div,log_inv]
  have heq : (1-z)*(z/e-1)+(1-1/e)*(z-e) = -(z-e)^2/e := by
    field_simp
    <;> ring
  have hh' : (1-z)*(log z-log e) ≤ (1-z)*(z/e-1) := by
    linarith only [h]
  apply sub_nonneg.mp
  calc
    0 ≤ (z-e)^2/e := hpos
    _ = -((1-z)*(z/e-1))-(1-1/e)*(z-e) := by linear_combination heq
    _ ≤ -((1-z)*(log z-log e))-(1-1/e)*(z-e) :=
      sub_le_sub_right (neg_le_neg hh') _
    _ = _ := by ring

theorem reliabilityPotential_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) :
    reliabilityPotential W := by
  intro hw M d N e hM hd he he'
  have hM2 : 2 ≤ M := by omega
  have hreg := hd.2.2.1
  letI := atomLaw_prob hw.1.2.2 hreg
  let Z := risk W d
  let c := log e+1-1/e
  have hc : c ≤ 0 := by
    unfold c
    have hh := log_nonpos he.le he'.le
    have h := (le_div_iff₀ he).mpr (by simpa using he'.le : 1 * e ≤ 1)
    linarith
  have hZ (a : Atom Y M 3) := risk_mem_Ioo_of_finiteCOne hw.1 hw.2.2 hM2 hreg a
  have hZint : Integrable Z (atomLaw W d) := atomLaw_integrable_bounded hw.1.2.2 hreg 1 fun a => by
    rw [abs_of_nonneg (hZ a).1.le]
    exact (hZ a).2.le
  have hZmean : (∫ a, Z a ∂atomLaw W d) ≤ e := by
    rw [atomLaw_integral hw.1.2.2 hreg hZint]
    exact ((mapOptimality_proof W hw.1 M d hreg).2.2.2.2.2.1).trans hd.2.2.2.2
  have hLpos (a : Atom Y M 3) : 0 ≤ potential (terminal W d a) :=
    potential_nonneg ((supportFacts_proof W hw.1).2 hw.2.2 |>.2.2 M d hM2 hreg a.1 (seedAt a) a.2.2)
  have hLint : Integrable (fun a => potential (terminal W d a)) (atomLaw W d) := by
    apply (atomLaw_integrable_iff hw.1.2.2 hreg _).2
    simpa only [abs_of_nonneg (hLpos _),integrable] using
      (stopped_potential_identity hw hEJS hM2 hreg).1
  have hLmean : (∫ a, potential (terminal W d a) ∂atomLaw W d) = terminalL W d :=
    atomLaw_integral hw.1.2.2 hreg hLint
  have hlinear : Integrable (fun a => (1-e)*log (1/e)+c*(Z a-e)) (atomLaw W d) :=
    (integrable_const _).add ((hZint.sub (integrable_const _)).const_mul _)
  have hmono := integral_mono hlinear hLint (fun a =>
    (negative_log_tangent (hZ a).1 (hZ a).2.le he).trans (potential_ge_peak_log
      ((supportFacts_proof W hw.1).2 hw.2.2 |>.2.2 M d hM2 hreg a.1 (seedAt a) a.2.2)))
  change (∫ a, (1-e)*log (1/e)+c*(Z a-e) ∂atomLaw W d) ≤ _ at hmono
  have h₁ := integral_add (integrable_const (μ := atomLaw W d) ((1-e)*log (1/e)))
    ((hZint.sub (integrable_const e)).const_mul c)
  have h₂ := integral_sub hZint (integrable_const e)
  simp only [Pi.add_apply,Pi.sub_apply] at h₁ h₂
  rw [h₁,integral_const_mul c (fun a => Z a-e),h₂,integral_const,integral_const,
    probReal_univ,one_smul,one_smul,hLmean] at hmono
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hc
    (sub_nonpos.mpr hZmean))).trans hmono

theorem terminalPotential_of_scalar {W : X → Y → ℝ} (hw : mainChannel W)
    (hEJS : ejsInput Y) {M : ℕ} {d : Code X Y M} (hM : 2 ≤ M) (hd : regular W d)
    {e : ℝ} (he : avg W d (risk W d) ≤ e) (hv : polarMoment W d < (1-e)/4) :
    (1-e-2*polarMoment W d)*log ((1-e-2*polarMoment W d)/(2*polarMoment W d)) -
      exp (-1) ≤ terminalL W d := by
  letI := atomLaw_prob hw.1.2.2 hd
  let Z := risk W d
  let A := fun a => potential (terminal W d a)
  have hZ (a : Atom Y M 3) := risk_mem_Ioo_of_finiteCOne hw.1 hw.2.2 hM hd a
  have hZi : Integrable Z (atomLaw W d) := atomLaw_integrable_bounded hw.1.2.2 hd 1 fun a => by
    rw [abs_of_nonneg (hZ a).1.le]; exact (hZ a).2.le
  have hVi : Integrable (fun a => Z a*(1-Z a)) (atomLaw W d) :=
    atomLaw_integrable_bounded hw.1.2.2 hd 1 fun a => by
      rw [abs_of_nonneg (mul_nonneg (hZ a).1.le (sub_nonneg.mpr (hZ a).2.le))]
      exact (mul_le_of_le_one_right (hZ a).1.le (by linarith [(hZ a).1])).trans (hZ a).2.le
  have hZmean : (∫ a, Z a ∂atomLaw W d) ≤ e :=
    (atomLaw_integral hw.1.2.2 hd hZi).trans_le he
  have hVmean : (∫ a, Z a*(1-Z a) ∂atomLaw W d) = polarMoment W d :=
    atomLaw_integral hw.1.2.2 hd hVi
  have h := scalarBound_proof (Atom Y M 3) (atomLaw W d) Z e (measurable_of_countable _)
    (ae_of_all _ fun a => ⟨(hZ a).1.le,(hZ a).2.le⟩) hZmean
  rw [hVmean] at h
  have hb := h (polarMoment_pos hw hM hd) hv
  have hA (a : Atom Y M 3) : 0 ≤ A a :=
    potential_nonneg ((supportFacts_proof W hw.1).2 hw.2.2 |>.2.2 M d hM hd a.1 (seedAt a) a.2.2)
  have hAi : Integrable A (atomLaw W d) := (atomLaw_integrable_iff hw.1.2.2 hd _).2 (by
    simp_rw [abs_of_nonneg (hA _)]
    exact (stopped_potential_identity hw hEJS hM hd).1)
  have hmean : (∫ a, A a ∂atomLaw W d) = terminalL W d := atomLaw_integral hw.1.2.2 hd hAi
  have hB : (∫⁻ a, weightedLog (Z a) ∂atomLaw W d) ≤ ENNReal.ofReal (terminalL W d) := by
    rw [← hmean,ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA)]
    apply lintegral_mono
    intro a
    change weightedLog (Z a) ≤ ENNReal.ofReal (A a)
    rw [weightedLog,ite_eq_right (hZ a).1.ne']
    exact ENNReal.ofReal_le_ofReal (potential_ge_peak_log
      ((supportFacts_proof W hw.1).2 hw.2.2 |>.2.2 M d hM hd a.1 (seedAt a) a.2.2))
  have hL : 0 ≤ terminalL W d := by
    rw [← hmean]
    exact integral_nonneg hA
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp (hb.trans hB)

end VLF
