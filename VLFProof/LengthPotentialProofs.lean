module

public import VLFProof.TerminalPotentialProofs
public import VLFProof.ConcentrationProofs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A length-dominated error polar moment yields the logarithmic potential lower bound. -/
private theorem scalar_log_length_estimate {b K : ℝ} (hb : 0 < b) (hK : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ e v : ℝ,
      0 ≤ e → b ≤ 1-e → 0 < v → v ≤ K*log N/N →
        v < (1-e)/4 ∧
        (1-e)*log N - D*log (log N) ≤
          (1-e-2*v)*log ((1-e-2*v)/(2*v)) - exp (-1) := by
  let G := |log (b/(4*K))|
  let D := G+4
  have hG : 0 ≤ G := abs_nonneg _
  refine ⟨D,by unfold D; linarith,?_⟩
  have hNlog : ∀ᶠ N : ℝ in atTop, 1 ≤ log (log N) :=
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1
  have hnlog : ∀ᶠ N : ℝ in atTop, 1 ≤ log N := tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [hNlog,hnlog,eventually_gt_atTop (1:ℝ),
    isLittleO_log_id_atTop.bound (show 0 < b/(8*K) by positivity),
    (isLittleO_pow_log_id_atTop (n := 2)).bound (show 0 < 1/(2*K) by positivity)]
    with N hll hl hN hlittle hsq
  intro e v he heB hv hvol
  have hNp := zero_lt_one.trans hN
  have hlog : 0 < log N := zero_lt_one.trans_le hl
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hNp.le,abs_of_nonneg hlog.le] at hlittle
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hNp.le,abs_of_nonneg (sq_nonneg (log N))] at hsq
  have hvb : v ≤ b/8 := by
    apply hvol.trans
    apply (div_le_iff₀ hNp).mpr
    have h := mul_le_mul_of_nonneg_left hlittle hK.le
    convert h using 1
    field_simp
  have hsmall : v < (1-e)/4 := by linarith only [heB,hb,hvb]
  have hvl : 2*v*log N ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hNp).mp hvol) hlog.le
    have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2*K by positivity)
    have hfield : 2*K*(1/(2*K)*N) = N := by field_simp
    rw [hfield] at hh
    have ht : (2*v*log N)*N ≤ 1*N := by nlinarith only [h,hh]
    exact le_of_mul_le_mul_right ht hNp
  let t := 1-e-2*v
  have ht : b/2 ≤ t := by unfold t; linarith only [heB,hvb,hb]
  have ht0 : 0 ≤ t := by linarith only [ht,hb]
  have ht1 : t ≤ 1 := by unfold t; linarith only [he,hv]
  have hq : 0 < b/(4*K) := by positivity
  have hratio : b/(4*K) * (N/log N) ≤ t/(2*v) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*v)).mpr
    calc
      _ ≤ (b/(4*K) * (N/log N)) * (2*(K*log N/N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvol (by norm_num)) (by positivity)
      _ = b/2 := by field_simp; ring
      _ ≤ _ := ht
  have hlogratio := log_le_log (mul_pos hq (div_pos hNp hlog)) hratio
  rw [log_mul hq.ne' (div_pos hNp hlog).ne',log_div hNp.ne' hlog.ne'] at hlogratio
  have hgl := neg_abs_le (log (b/(4*K)))
  have hlower : log N - (log (log N)+G) ≤ log (t/(2*v)) := by
    change -G ≤ log (b/(4*K)) at hgl
    linarith only [hgl,hlogratio]
  have hLg : 0 ≤ log (log N)+G := by linarith
  have hmult := mul_le_mul_of_nonneg_left hlower ht0
  have hloss := mul_le_of_le_one_left hLg ht1
  have hD : log (log N)+G+3 ≤ D*log (log N) := by
    have hh := mul_le_mul_of_nonneg_left hll (by linarith : 0 ≤ G+3)
    unfold D
    nlinarith only [hh,hll]
  have hexp : exp (-1 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  refine ⟨hsmall,?_⟩
  change (1-e)*log N-D*log (log N) ≤ t*log (t/(2*v))-exp (-1)
  unfold t at hmult hloss ⊢
  nlinarith only [hmult,hloss,hvl,hD,hexp]

theorem lengthPotential_proof (W : X → Y → ℝ) (hEJS : ejsInput Y) (hsib : sibsonInput W) :
    lengthPotential W := by
  intro hw bar hbar c D hc hD
  letI := hw.1.1
  obtain ⟨p,hp,hcap⟩ := exists_capacity_eq hw.1.2.2
  let b := 1-bar
  have hb : 0 < b := sub_pos.mpr hbar.2
  let B := bCh W p ^ 2 / (4*c) + cZero + D
  let K := B/(kappa*c)
  have hB : 0 < B := by
    unfold B cZero
    positivity
  have hK : 0 < K := div_pos hB (mul_pos kappa_pos hc)
  obtain ⟨Dl,hDl,hLen⟩ := scalar_log_length_estimate hb hK
  refine ⟨max K Dl,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hLen,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 0,
    eventually_ge_atTop ((log (1/b)+1)/c)] with N hN h1 hl hll hn
  intro e he M d hd hM hwidth hdef
  have hNp : 0 < N := hd.1
  have hDpos : 0 < width M := (mul_pos hc hNp).trans_le hwidth
  have hM' : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hlarge : 1/b < (M:ℝ)-1 := (log_lt_log_iff (by positivity) (sub_pos.mpr hM')).mp
    (by unfold width at hwidth; have hh := (div_le_iff₀ hc).mp hn; linarith)
  have he' : e < 1-1/(M:ℝ) := by
    have hh := (div_lt_iff₀ hb).mp hlarge
    have hm := (div_lt_iff₀ (show 0 < (M:ℝ) by linarith only [hM'])).mpr
      (show 1 < b*M by nlinarith only [hh,hb])
    unfold b at hm
    linarith only [hm,he.2]
  have hv := (terminalConcentration_proof W hsib) hw.1 hw.2.1 p ⟨hp,hcap⟩ M d N e hd hM he'
  have hBound : polarMoment W d ≤ K*log N/N := by
    have hterm : bCh W p ^ 2*N/(4*width M) ≤ bCh W p ^ 2/(4*c) := by
      calc
        _ ≤ bCh W p ^ 2*N/(4*(c*N)) :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hNp.le)
            (by positivity) (mul_le_mul_of_nonneg_left hwidth (by norm_num))
        _ = _ := by field_simp [hc.ne',hNp.ne']
    have hnum : bCh W p ^ 2*N/(4*width M)+fanoDeficit W N M e+cZero ≤ B*log N := by
      have hh := mul_le_mul_of_nonneg_left hl
        (show 0 ≤ bCh W p ^ 2/(4*c)+cZero by unfold cZero; positivity)
      unfold B
      nlinarith only [hterm,hdef,hh]
    have hv' := (le_div_iff₀ (mul_pos kappa_pos hDpos)).mp hv
    have hh := mul_le_mul_of_nonneg_left hwidth (show 0 ≤ polarMoment W d*kappa by
      exact mul_nonneg (polarMoment_pos hw (by omega : 2 ≤ M) hd.2.2.1).le kappa_pos.le)
    have hmul : K*(kappa*c) = B := div_mul_cancel₀ _ (mul_pos kappa_pos hc).ne'
    apply (le_div_iff₀ hNp).mpr
    have hcomp : polarMoment W d * (kappa*c*N) ≤ B*log N := by
      nlinarith only [hv',hnum,hh]
    apply (le_of_mul_le_mul_right _ (mul_pos kappa_pos hc))
    nlinarith only [hcomp,congrArg (·*log N) hmul]
  have hvp := polarMoment_pos hw (by omega : 2 ≤ M) hd.2.2.1
  obtain ⟨hsmall,hLower⟩ := hN e (polarMoment W d) he.1 (sub_le_sub_left he.2 1) hvp hBound
  have hmap : avg W d (risk W d) ≤ e :=
    ((mapOptimality_proof W hw.1 M d hd.2.2.1).2.2.2.2.2.1).trans hd.2.2.2.2
  have hFin := terminalPotential_of_scalar hw hEJS (by omega : 2 ≤ M) hd.2.2.1 hmap hsmall
  refine ⟨hvp,hBound.trans ?_,?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hl)) hNp.le
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hll) _).trans
      (hLower.trans hFin)

end VLF
