module

public import VLFProof.FanoProofs
public import VLFProof.CapacityProofs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public noncomputable section
open InfoTheory Real Filter Asymptotics
open scoped Topology
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem log_nat_tendsto_atTop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_eventually_linear_bound {X Y : Type} [Fintype X] [Fintype Y]
    (W : X → Y → ℝ) {η : ℝ} (hη : η < cOne W) :
    ∀ᶠ n : ℕ in atTop, ∀ bar e, inRange W bar η n e →
      scale n e ≤ (cOne W - η) * (n : ℝ) := by
  have hc : 0 < cOne W-η := sub_pos.mpr hη
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.bound hc)
  filter_upwards [hh] with n hn
  intro bar e he
  exact max_le (by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg hn0] at hn
    exact (le_abs_self _).trans hn) he.2.2

theorem competitiveScale_proof (W : X → Y → ℝ) : competitiveScale W := by
  intro hw bar hbar η hη
  have hc := hw.2.1
  have hC1 : 0 < cOne W := hc.trans (capacity_lt_cOne hw.1 hc hw.2.2)
  let c₀ := capacity W/cOne W*η
  let c := c₀/2
  let D := (capacity W+log 2)/(1-bar)
  have hc₀ : 0 < c₀ := mul_pos (div_pos hc hC1) hη.1
  have hbar' := sub_pos.mpr hbar.2
  have hD : 0 < D := div_pos (add_pos hc (log_pos (by norm_num))) hbar'
  let B := max 3 (1/(1-bar))
  have hB : 0 < B := zero_lt_three.trans_le (le_max_left _ _)
  have hBln := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((log B+1)/c₀)
  have hcln := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((log 2)/c)
  refine ⟨c,D,div_pos hc₀ (by norm_num),hD,?_⟩
  filter_upwards [scale_eventually_linear_bound W hη.2, hBln, hcln,
    eventually_ge_atTop (1 : ℕ)] with n hn hb hlog2 hn₀
  intro e he M d hd hu
  have hreg := hd.2.2.1
  have hMpos : (0:ℝ) < M := by exact_mod_cast hreg.1
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hreg.1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have he0 := he.1.le
  have he1 : e < 1 := he.2.1.trans_lt hbar.2
  have hden := sub_pos.mpr he1
  have hbin := binEntropy_nonneg he0 he1.le
  have hscale := hn bar e he
  have hC : (0:ℝ) ≤ capacity W/cOne W := (div_pos hc hC1).le
  have hlin : c₀*n ≤ log (M:ℝ) := by
    have hfrac : (n:ℝ)*capacity W ≤ ((n:ℝ)*capacity W + binEntropy e)/(1-e) :=
      (le_div_iff₀ hden).mpr (by
        have := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ) by positivity) hc.le) he0
        nlinarith only [this,hbin])
    have hm := mul_le_mul_of_nonneg_left hscale hC
    have hcancel : capacity W/cOne W*cOne W = capacity W := div_mul_cancel₀ _ hC1.ne'
    unfold upper at hu
    unfold c₀
    nlinarith only [hfrac,hm,hu, mul_le_mul_of_nonneg_right hcancel.le (show 0 ≤ (n:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hcancel.ge (show 0 ≤ (n:ℝ) by positivity)]
  have hbM : B < (M:ℝ) := by
    apply (log_lt_log_iff hB hMpos).mp
    have hh := (div_le_iff₀ hc₀).mp hb
    linarith only [hlin,hh]
  have hm3 : 3 ≤ M := by exact_mod_cast ((le_max_left _ _).trans hbM.le : (3:ℝ) ≤ M)
  have hbarM : 1/(M:ℝ) < 1-bar := by
    have hh := (div_lt_iff₀ hbar').mp ((le_max_right _ _).trans_lt hbM)
    exact (div_lt_iff₀ hMpos).mpr (by linarith only [hh])
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hwidth : log (M:ℝ)-log 2 ≤ width M := by
    unfold width
    rw [← log_div hMpos.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith only [hM'])
  have hlo : c*n ≤ width M := by
    have hh := (div_le_iff₀ (show 0 < c from div_pos hc₀ (by norm_num))).mp hlog2
    have hh' : c₀ * (n:ℝ) = 2*(c*n) := by unfold c; ring
    rw [hh'] at hlin
    linarith only [hlin,hwidth,hh]
  have hf := (stoppedShannon_proof W hw.1 M d hreg).2.2.2
  have hhi : (1-bar)*log (M:ℝ) ≤ (capacity W+log 2)*n := by
    have hh := (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (hd.2.2.2.2.trans he.2.1) 1) (log_nonneg hM1)).trans hf
    have ht := mul_le_mul_of_nonneg_left hd.2.2.2.1 hc.le
    have hb' := mul_le_mul_of_nonneg_left hn' (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
    linarith only [hh,ht,hb',binEntropy_le_log_two (p := error W d)]
  refine ⟨hm3,by linarith only [he.2.1,hbarM],hlo,?_,?_⟩
  · have hupper : log (M:ℝ) ≤ ((capacity W+log 2)*n)/(1-bar) :=
      (le_div_iff₀ hbar').mpr (by simpa only [mul_comm (log (M:ℝ))] using hhi)
    calc
      width M ≤ log (M:ℝ) :=
        log_le_log (sub_pos.mpr (by linarith : (1:ℝ)<M)) (sub_le_self _ zero_le_one)
      _ ≤ _ := hupper
      _ = _ := by unfold D; ring
  · unfold fanoDeficit
    unfold upper at hu
    have hh := (div_le_iff₀ hden).mp (show
      (n*capacity W+binEntropy e)/(1-e) ≤ log (M:ℝ) + capacity W/cOne W*scale n e from by linarith)
    nlinarith only [hh]

end VLF
