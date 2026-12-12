module

public import VLFProof.Achievability

public noncomputable section
open InfoTheory Real
namespace VLF.Ach

theorem rounding_proof : rounding := by
  intro t ht
  have he := exp_pos t
  have hfloor : 1 ≤ Nat.floor (exp t) :=
    (Nat.one_le_floor_iff _).2 (Real.one_le_exp_iff.2 ht.le)
  have hcast : 0 < (Nat.floor (exp t) : ℝ) := by exact_mod_cast (show 0 < Nat.floor (exp t) by omega)
  have h₁ : log (Nat.floor (exp t) : ℝ) ≤ t := by
    simpa only [log_exp] using log_le_log hcast (Nat.floor_le he.le)
  have h₂ : t < log ((rounded t : ℕ) : ℝ) := by
    rw [← log_exp t]
    apply log_lt_log he
    simpa [rounded, add_comm] using Nat.lt_floor_add_one (exp t)
  refine ⟨by unfold rounded; omega, ?_, h₂⟩
  simpa [rounded, mTilde] using h₁

theorem tuning_proof : tuning := by
  intro M s hM hs
  have hm : 1 ≤ mTilde M := by
    have h : (2 : ℝ) ≤ M := by exact_mod_cast hM
    unfold mTilde
    linarith
  have hm₀ : 0 < mTilde M := by linarith
  have hs₀ : 0 < s := by linarith
  have hl := log_le_sub_one_of_pos hs₀
  have htwo : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hd : 0 < accept s := by unfold accept; linarith
  have hg : gammaTwo M s - gammaOne M s = accept s := by
    unfold gammaTwo gammaOne accept
    ring
  have hga : gammaOne M s + accept s = gammaTwo M s := by linarith
  have hr : exp (-gammaTwo M s) =
      (mTilde M)⁻¹ * (exp (-s) * (2 : ℝ)⁻¹) := by
    rw [gammaTwo, show -(log (mTilde M) + s + log 2) =
      -log (mTilde M) + (-s + -log 2) by ring, exp_add, exp_add, exp_neg (log _),
      exp_neg (log _), exp_log hm₀, exp_log (by norm_num : (0 : ℝ) < 2)]
  refine ⟨add_pos_of_nonneg_of_pos (log_nonneg hm) (log_pos hs),
    by linarith, hd, ?_, ?_, hg⟩
  · rw [residual, hga, hr]
    field_simp
    <;> ring
  · rw [gammaOne, exp_neg, exp_add, exp_log hm₀, exp_log hs₀]
    field_simp
    <;> ring
/-- The last step from the explicit feasible witness to the operational lower bound. -/
theorem uniformAchievability_of_witness {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (hmax : operationalMaximum W) (hwit : uniformWitness W) : uniformAchievability W := by
  intro hw bar hbar
  obtain ⟨p,a,r,K,_,_,_,hb⟩ := hwit hw.1.2.2 hw.2.1 hw.2.2
  obtain ⟨hK,h⟩ := hb bar hbar.1 hbar.2
  refine ⟨loss W K bar, hK.le, ?_⟩
  intro η hη
  filter_upwards [h η hη.1 hη.2, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn₀
  intro e he
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he' : e ∈ Set.Ico (0 : ℝ) 1 := ⟨he.1.le,he.2.1.trans_lt hbar.2⟩
  let M := rounded (exponent W K n e)
  obtain ⟨_,_,_,_,_,_,hM,_,_,_,_,_,_,_,had,_,_,hl⟩ := hn e he
  have hbound : M ≤ mStar W n e := (hmax hw.1 n e hN he').2 had
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlog : log (M : ℝ) ≤ logM W n e :=
    log_le_log hMpos (by exact_mod_cast hbound)
  exact hl.le.trans hlog

end VLF.Ach
