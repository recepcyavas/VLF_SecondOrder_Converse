module

public import VLFProof.EarlyTailProofs

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF.Early

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem centered_snoc (W : X → Y → ℝ) (p : X → ℝ)
    {M n : ℕ} (d : Code X Y M) (z : Window Y M n) (y : Y) :
    centered W p d (n := n+1) (z.1,Fin.snoc z.2 y) =
      centered W p d z + (density W p (d.enc n z.1 z.2) y-drift W p (d.enc n z.1 z.2)) := by
  unfold centered
  rw [Fin.sum_univ_castSucc]
  have he (i : Fin n) : inputAt d (n := n+1) (z.1,Fin.snoc z.2 y) i.castSucc =
      inputAt d z i := by
    unfold inputAt
    congr 1
    funext j
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Y) y z.2 (Fin.castLE i.isLt.le j)
  have hlast : inputAt d (n := n+1) (z.1,Fin.snoc z.2 y) (Fin.last n) =
      d.enc n z.1 z.2 := by
    unfold inputAt
    congr 1
    funext j
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Y) y z.2 j
  simp_rw [he,hlast,Fin.snoc_castSucc,Fin.snoc_last]

theorem martingaleSteps_proof (W : X → Y → ℝ) : martingaleSteps W := by
  intro hw hc p hp
  have hdrift (x : X) : drift W p x = relEntropyReal (W x) (outDist p W) := by
    unfold drift expect density relEntropyReal
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hcap (x : X) : drift W p x ≤ capacity W := by
    rw [hdrift]
    exact (relEntropy_le_capacity hp.1 hw.2.2 hp.2 x).2
  refine ⟨fun x => ⟨hdrift x,hcap x,?_⟩,?_⟩
  · intro y y' hy hy'
    obtain ⟨l,u,hlu,hwidth,h⟩ := row_density_interval hw.2.2 p x
    have h₁ := h y hy
    have h₂ := h y' hy'
    exact (abs_le.mpr ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩).trans hwidth
  · intro M d hd n z
    refine ⟨?_,?_⟩
    · simp only [centered_snoc]
      unfold expect
      simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
        (hw.2.2 _).sum_eq_one,mul_one]
      rw [← expect,← drift,sub_self,add_zero]
    · unfold infoSum centered
      rw [Finset.sum_sub_distrib]
      apply sub_le_sub_left
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hcap (inputAt d z i)
      simpa using h

end VLF.Early
