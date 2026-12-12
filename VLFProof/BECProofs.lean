module

public import VLFProof.BEC
public import VLFProof.CodeProofs

public noncomputable section
open InfoTheory InfoTheory.CoverThomas
open scoped Classical
namespace VLF.BEC

theorem receiveLength_nonneg {M : ℕ} (hM : 2 ≤ M) : 0 ≤ ell M := by
  have hm : 0 < M := by omega
  have hp : 2 ^ k M ≤ M := Nat.pow_log_le_self 2 hm.ne'
  have hpr : (2 : ℝ) ^ k M ≤ M := by exact_mod_cast hp
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  unfold ell
  have h := (div_le_one₀ hm').2 hpr
  positivity

theorem minimumLength_of_stoppedCount (hz : devassyZeroInput) (hmix : guessMixture)
    (hcount : stoppedCount) : minimumLength := by
  intro M hM δ hδ e
  obtain ⟨z,hzreg,hzero,hztime⟩ := hz M hM δ hδ
  have hden : 0 < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hm : (0 : ℝ) < M := by linarith
  have hd : 0 < 1-δ := sub_pos.mpr hδ.2
  have hell := receiveLength_nonneg hM
  have hmono : Antitone (transmit M) := by
    intro a b hab
    unfold transmit
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith only [mul_le_mul_of_nonneg_left hab hm.le]
  constructor
  · intro he
    have he' : e * M ≤ M - 1 := by
      have hb := mul_le_mul_of_nonneg_right he.2 hm.le
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hm.ne'] at hb
      exact hb
    have hq : transmit M e ∈ Set.Icc (0 : ℝ) 1 := by
      unfold transmit
      exact ⟨div_nonneg (by nlinarith only [he']) hden.le,
        (div_le_one₀ hden).2 (by nlinarith only [mul_nonneg hm.le he.1])⟩
    have herror : (1-transmit M e) * (1 - 1/(M : ℝ)) = e := by
      unfold transmit
      field_simp
      <;> ring
    obtain ⟨c,hc,hce,hct⟩ := hmix M hM δ hδ z hzreg hzero _ hq
    rw [herror] at hce
    have hlower : ∀ d : Code Bool Erased M, regular (bec δ) d → error (bec δ) d ≤ e →
        optimum M δ e ≤ mean (bec δ) d := by
      intro d hreg herr
      obtain ⟨hrec,hlo⟩ := hcount M hM δ hδ d hreg
      rw [hrec] at hlo
      unfold optimum
      rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm _ (1-δ)]
      exact (mul_le_mul_of_nonneg_right (hmono herr) hell).trans hlo
    have ht : mean (bec δ) c = optimum M δ e :=
      le_antisymm (hct ▸ mul_le_mul_of_nonneg_left hztime hq.1) (hlower c hc hce.le)
    refine ⟨⟨c,hc,hce.le,ht⟩, ?_⟩
    intro t ht
    obtain ⟨d,hreg,herr,rfl⟩ := ht
    exact hlower d hreg herr
  · intro he
    obtain ⟨c,hc,hce,hct⟩ := hmix M hM δ hδ z hzreg hzero 0 (by norm_num)
    refine ⟨⟨c,hc,?_ , by simpa using hct⟩, ?_⟩
    · rw [hce]
      simpa using he.1
    · intro t ht
      obtain ⟨d,hreg,_,rfl⟩ := ht
      exact tsum_nonneg fun a => mul_nonneg
        (mass_nonneg (bec_isChannel hδ.1 hδ.2.le) hreg a) (Nat.cast_nonneg _)

end VLF.BEC
