module

public import VLFProof.EarlyLawProofs
public import VLFProof.RowRenyiProofs

public noncomputable section
open InfoTheory Real
open scoped Classical
namespace VLF.Early

variable {X Y : Type} [Fintype X] [Fintype Y] {M n : ℕ}

theorem infoSum_snoc {X Y : Type} [Fintype X] [Fintype Y] {M n : ℕ} (W : X → Y → ℝ) (p : X → ℝ)
    (d : Code X Y M) (z : Window Y M n) (y : Y) :
    infoSum W p d (n := n+1) (z.1,Fin.snoc z.2 y) =
      infoSum W p d z + density W p (d.enc n z.1 z.2) y := by
  unfold infoSum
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

theorem exp_centered_row_le {W : X → Y → ℝ} (hw : dmc W) {p : X → ℝ}
    (hp : optimal W p) (x : X) {s : ℝ} (hs : 0 < s) :
    expect (W x) (fun y => exp (s*(density W p x y-capacity W))) ≤
      exp (s^2*bCh W p^2/8) := by
  let A := expect (W x) (fun y => exp (s*density W p x y))
  have hA : 0 < A := by
    obtain ⟨y,hy⟩ := exists_pos_of_isPMF (hw.2.2 x)
    exact (mul_pos (exp_pos _) hy).trans_le (Finset.single_le_sum
      (fun z _ => mul_nonneg (exp_pos _).le ((hw.2.2 x).nonneg z)) (Finset.mem_univ y))
  have hh := (div_le_iff₀ hs).mp (row_log_moment_le hw hp x s hs)
  have he := exp_le_exp.mpr hh
  rw [exp_log hA] at he
  have hfact (y : Y) : exp (s*(density W p x y-capacity W)) =
      exp (-s*capacity W) * exp (s*density W p x y) := by
    rw [← exp_add]
    congr 1
    ring
  unfold expect
  simp_rw [hfact,mul_assoc,← Finset.mul_sum]
  change exp (-s*capacity W)*A ≤ _
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

theorem exp_centered_prefix_le {W : X → Y → ℝ} (hw : dmc W) {p : X → ℝ}
    (hp : optimal W p) {d : Code X Y M} (hd : regular W d) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    expect (physicalAt W d n) (fun z => exp (s*(infoSum W p d z - n*capacity W))) ≤
      exp (n*(s^2*bCh W p^2/8)) := by
  induction n with
  | zero =>
    have hP : IsPMF (physicalAt W d 0) :=
      fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw.2.2 0
    unfold expect
    simp only [infoSum,Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_mul,
      sub_zero,mul_zero,exp_zero,one_mul,hP.sum_eq_one,le_refl]
  | succ n ih =>
    let a := s^2*bCh W p^2/8
    let g := fun z : Window Y M n => exp (s*(infoSum W p d z-n*capacity W))
    unfold expect at *
    rw [Fintype.sum_prod_type]
    have hterm (u : Fin 3 × Fin M) (z : Hist Y n) (y : Y) :
        exp (s*(infoSum W p d (n := n+1) (u,Fin.snoc z y)-(n+1:ℕ)*capacity W)) =
          g (u,z)*exp (s*(density W p (d.enc n u z) y-capacity W)) := by
      rw [infoSum_snoc W p d (u,z) y]
      unfold g
      rw [← exp_add]
      congr 1
      push_cast
      ring
    simp_rw [InfoTheory.sum_snoc n, hterm,physicalAt,fbLaw_snoc]
    calc
      _ = ∑ u : Fin 3 × Fin M, ∑ z : Hist Y n, (g (u,z)*physicalAt W d n (u,z)) *
          expect (W (d.enc n u z)) (fun y => exp (s*(density W p (d.enc n u z) y-capacity W))) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
        unfold expect physicalAt
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ u : Fin 3 × Fin M, ∑ z : Hist Y n, (g (u,z)*physicalAt W d n (u,z))*exp a :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (exp_centered_row_le hw hp (d.enc n u z) hs)
            (mul_nonneg (exp_pos _).le
              ((fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw.2.2 n).nonneg (u,z)))
      _ = (∑ z : Window Y M n, g z * physicalAt W d n z)*exp a := by
        simp only [Fintype.sum_prod_type,Finset.sum_mul]
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right ih (exp_pos a).le).trans_eq
        rw [← exp_add]
        congr 1
        push_cast
        unfold a
        ring

private theorem exp_upper_event {A : Type} [Fintype A] {q : A → ℝ} (hq : IsPMF q)
    (f : A → ℝ) {s t : ℝ} (hs : 0 < s) :
    exp (s*t) * eventProb q (fun a => t ≤ f a) ≤ expect q (fun a => exp (s*f a)) := by
  unfold eventProb InfoTheory.prob expect
  rw [Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : t ≤ f z
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs.le))
      (hq.nonneg z)
  · rw [ite_eq_right h,mul_zero]
    exact mul_nonneg (exp_pos _).le (hq.nonneg z)

theorem fixedTimeTail_proof (W : X → Y → ℝ) : fixedTimeTail W := by
  intro hw hc p hp M d hd n
  let P := physicalAt W d n
  let f := fun z : Window Y M n => infoSum W p d z-n*capacity W
  have hP : IsPMF P := fbLaw_isPMF (prior_isPMF hd.1 hd.2.1) hw.2.2 n
  constructor
  · intro hB hn a ha
    have hD : 0 < (n:ℝ)*bCh W p^2 := mul_pos (by exact_mod_cast hn) (sq_pos_of_pos hB)
    let s := 4*a/((n:ℝ)*bCh W p^2)
    have hs : 0 < s := div_pos (by positivity) hD
    have h := (exp_upper_event hP f (t := a) hs).trans (exp_centered_prefix_le hw hp hd hs n)
    have hh := (le_div_iff₀ (exp_pos (s*a))).mpr (by simpa only [mul_comm (exp (s*a))] using h)
    refine hh.trans_eq ?_
    rw [← exp_sub]
    congr 1
    unfold s
    field_simp
    ring
  · intro hb z hz
    by_contra! hbad
    let a := f z
    have ha : 0 < a := sub_pos.mpr hbad
    have hEvent : 0 < eventProb P (fun z' => a ≤ f z') := by
      unfold eventProb InfoTheory.prob
      exact hz.trans_le (Finset.single_le_sum (fun j _ => hP.nonneg j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z,le_rfl⟩))
    let t := eventProb P (fun z' => a ≤ f z')
    have ht : 0 < t := hEvent
    let s := (|log t|+1)/a
    have hs : 0 < s := div_pos (by positivity) ha
    have h := (exp_upper_event hP f (t := a) hs).trans (exp_centered_prefix_le hw hp hd hs n)
    rw [hb] at h
    simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div,exp_zero] at h
    change exp (s*a)*t ≤ 1 at h
    have hh := log_le_log (mul_pos (exp_pos _) ht) h
    rw [log_mul (exp_pos _).ne' ht.ne',log_exp,log_one] at hh
    have he : s*a = |log t|+1 := div_mul_cancel₀ _ ha.ne'
    linarith only [hh,he,neg_abs_le (log t)]

end VLF.Early


