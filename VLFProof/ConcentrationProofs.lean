module

public import VLFProof.EndpointProofs
public import VLFProof.RowRenyiProofs

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem peak_bounds {M : ℕ} {p : Fin M → ℝ} (hp : IsPMF p) :
    0 ≤ peak p ∧ peak p ≤ 1 := by
  obtain ⟨j,hj⟩ := exists_pos_of_isPMF hp
  have hle : p j ≤ peak p := le_csSup (Set.finite_range _).bddAbove ⟨j,rfl⟩
  refine ⟨hj.le.trans hle, csSup_le ⟨p j,⟨j,rfl⟩⟩ ?_⟩
  rintro _ ⟨i,rfl⟩
  exact hp.le_one i

/-- Lemma 4, obtained by combining the two Rényi estimates and MAP optimality. -/
theorem terminalConcentration_proof (W : X → Y → ℝ) (hsib : sibsonInput W) :
    terminalConcentration W := by
  intro hw hc p hp M d N e hd hM _
  have hr := hd.2.2.1
  have hD : 0 < width M := by
    unfold width
    have h : (3 : ℝ) ≤ M := by exact_mod_cast hM
    exact log_pos (by linarith)
  let s := 2 / width M
  have hs : 0 < s := div_pos (by norm_num) hD
  have hα : 1 < orderM M := by unfold orderM; linarith
  have hrenyi := stoppedRenyi_proof W hw M d hr (orderM M) hα
  have hC := sibsonExcess_proof W hsib hw p hp s hs
  have hmean : 0 ≤ mean W d := tsum_nonneg fun a =>
    mul_nonneg (mass_nonneg hw.2.2 hr a) (Nat.cast_nonneg _)
  let B := capacity W + s * bCh W p ^ 2 / 8
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlow : log (M : ℝ) - terminalR W d (orderM M) ≤ B * N :=
    (hrenyi.trans (mul_le_mul_of_nonneg_right hC hmean)).trans
      (mul_le_mul_of_nonneg_left hd.2.2.2.1 hB)
  let R := risk W d
  let V := fun a => R a * (1-R a)
  have hR (a : Atom Y M 3) : R a ∈ Set.Icc (0 : ℝ) 1 := by
    have hh := peak_bounds (rho_isPMF hw.2.2 hr a.1 (seedAt a) a.2.2)
    exact ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
  have hiR : integrable W d R := integrable_of_bounded hw.2.2 hr (K := 1) fun a => by
    rw [abs_of_nonneg (hR a).1]
    exact (hR a).2
  have hiV : integrable W d V := integrable_of_bounded hw.2.2 hr (K := 1) fun a => by
    have h := mul_nonneg (hR a).1 (sub_nonneg.mpr (hR a).2)
    rw [abs_of_nonneg h]
    exact (mul_le_of_le_one_right (hR a).1 (by linarith [(hR a).1])).trans (hR a).2
  have havg : avg W d R ≤ e := (mapOptimality_proof W hw M d hr).2.2.2.2.2.1.trans hd.2.2.2.2
  have hiReny : integrable W d (fun a => renyi (orderM M) (terminal W d a)) :=
    integrable_of_bounded hw.2.2 hr (K := log M) fun a => by
      have hp' : IsPMF (terminal W d a) := rho_isPMF hw.2.2 hr a.1 (seedAt a) a.2.2
      obtain ⟨h0,h1⟩ := renyi_bounds hp' hα
      rw [abs_of_nonneg h0]
      exact h1
  have hupper : terminalR W d (orderM M) ≤
      avg W d R * width M - (kappa * width M) * polarMoment W d + cZero := by
    let F := fun a : Atom Y M 3 => mass W d a * (R a * width M)
    let G := fun a : Atom Y M 3 => mass W d a * ((kappa * width M) * V a)
    have hF : Summable F := by simpa only [F,mul_assoc] using hiR.mul_right (width M)
    have hG : Summable G := by
      convert hiV.mul_left (kappa*width M) using 1
      funext a
      dsimp only [G]
      ring
    have h := Summable.tsum_le_tsum
      (f := fun a => mass W d a * renyi (orderM M) (terminal W d a))
      (g := fun a => F a - G a + mass W d a*cZero)
      (fun a => by
        have hp' := rho_isPMF hw.2.2 hr a.1 (seedAt a) a.2.2
        have hh := pointwiseRenyi_proof M hM _ hp'
        change renyi (orderM M) (terminal W d a) ≤ R a * width M -
          kappa * R a * (1-R a) * width M + cZero at hh
        have hh' := mul_le_mul_of_nonneg_left hh (mass_nonneg hw.2.2 hr a)
        dsimp only [F,G,V]
        nlinarith only [hh'])
      hiReny ((hF.sub hG).add (hr.2.2.1.summable.mul_right cZero))
    rw [Summable.tsum_add (hF.sub hG) (hr.2.2.1.summable.mul_right cZero),
      Summable.tsum_sub hF hG] at h
    have hFsum : (∑' a, F a) = avg W d R * width M := by
      simp_rw [F,← mul_assoc,tsum_mul_right]
      rfl
    have hGsum : (∑' a, G a) = (kappa * width M) * polarMoment W d := by
      simp_rw [G,mul_left_comm (mass W d _) (kappa*width M),tsum_mul_left]
      rfl
    rw [hFsum,hGsum,tsum_mul_right,hr.2.2.1.tsum_eq,one_mul] at h
    exact h
  have hM' : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hwlog : width M ≤ log (M : ℝ) :=
    log_le_log (sub_pos.mpr hM') (sub_le_self _ zero_le_one)
  have hwidth := (mul_le_mul_of_nonneg_right havg hD.le).trans
    (mul_le_mul_of_nonneg_left hwlog hd.2.1.1)
  have hb : B*N = capacity W*N + bCh W p ^ 2*N/(4*width M) := by
    unfold B s
    field_simp
    <;> ring
  rw [hb] at hlow
  apply (le_div_iff₀ (mul_pos kappa_pos hD)).mpr
  have hnonneg := binEntropy_nonneg hd.2.1.1 hd.2.1.2
  unfold fanoDeficit
  nlinarith only [hlow,hupper,hwidth,hnonneg]

end VLF
