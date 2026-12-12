module

public import VLFProof.Early
public import VLFProof.CodeProofs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public noncomputable section
open InfoTheory
open scoped Classical
namespace VLF.Early

variable {X Y : Type} [Fintype Y]

theorem layerCake_proof (W : X → Y → ℝ) : layerCake W := by
  intro hw M d hd
  dsimp only
  let Good := fun a : Atom Y M 3 => estimate d a = msg a
  let F := fun a : Atom Y M 3 => VLF.mass W d a * flag (Good a)
  let G := fun a : Atom Y M 3 => VLF.mass W d a * ((τ a : ℝ) * flag (Good a))
  let L := fun n : ℕ => VLF.prob W d (fun a => Good a ∧ n < τ a)
  have hmass := mass_nonneg hw.2.2 hd
  have hval : ∀ a : Atom Y M 3, |flag (Good a)| ≤ 1 := by
    intro a
    by_cases ha : Good a <;> simp [flag,ha]
  have hf : Summable F := integrable_of_bounded hw.2.2 hd hval
  have hg : Summable G := integrable_of_time_bound hw.2.2 hd (by
    intro a
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hval a) (Nat.cast_nonneg _))
  let J := fun (a : Atom Y M 3) (n : ℕ) => if n < τ a then F a else 0
  have hJnonneg : ∀ a n, 0 ≤ J a n := by
    intro a n
    by_cases hn : n < τ a <;> simp [J,hn,F,flag] <;> split <;> simp [hmass]
  have hrow : ∀ a, HasSum (J a) (G a) := by
    intro a
    have hs : ∀ n ∉ Finset.range (τ a), J a n = 0 := by
      intro n hn
      have hn' : ¬ n < τ a := fun h => hn (Finset.mem_range.mpr h)
      exact ite_eq_right hn'
    have hsum : ∑ n ∈ Finset.range (τ a), J a n = G a := by
      calc
        _ = ∑ _ ∈ Finset.range (τ a), F a := Finset.sum_congr rfl
          fun n hn => ite_eq_left (Finset.mem_range.mp hn)
        _ = G a := by simp [F,G]; ring
    exact hsum ▸ hasSum_sum_of_ne_finset_zero hs
  have hj : Summable fun an : (Atom Y M 3) × ℕ => J an.1 an.2 :=
    (summable_prod_of_nonneg (fun a => hJnonneg a.1 a.2)).2
      ⟨fun a => (hrow a).summable, by simpa only [funext fun a => (hrow a).tsum_eq] using hg⟩
  have hl : ∀ n, L n = ∑' a, J a n := by
    intro n
    apply tsum_congr
    intro a
    by_cases h : n < τ a <;> simp [J,F,flag,h]
  have htotal : HasSum L (∑' a, G a) := by
    rw [show L = fun n => ∑' a, J a n from funext hl]
    have hflip : Summable fun na : ℕ × (Atom Y M 3) => J na.2 na.1 :=
      (Equiv.prodComm _ _).summable_iff.mpr hj
    have hS := ((summable_prod_of_nonneg (fun a => hJnonneg a.2 a.1)).mp hflip).2
    have hEq : (∑' n, ∑' a, J a n) = ∑' a, G a := by
      calc
        (∑' n, ∑' a, J a n) = ∑' a, ∑' n, J a n :=
          Summable.tsum_comm (f := J) hj
        _ = ∑' a, G a := tsum_congr (fun a => (hrow a).tsum_eq)
    exact hEq ▸ hS.hasSum
  refine ⟨htotal, ?_⟩
  have hsuccess : (∑' a, F a) = 1 - error W d := by
    have he : integrable W d (fun a => flag (¬ Good a)) :=
      integrable_of_bounded (K := 1) hw.2.2 hd (fun a => by by_cases h : Good a <;> simp [flag,h])
    have hsum := hf.tsum_add he
    have hh : (fun a => F a + mass W d a * flag (¬ Good a)) = mass W d := by
      funext a
      by_cases ha : Good a <;> simp [F,flag,ha]
    rw [hh,hd.2.2.1.tsum_eq] at hsum
    change 1 = (∑' a, F a) + error W d at hsum
    linarith
  intro k
  have hpart : ∀ n, earlySuccess W d n + L n = 1 - error W d := by
    intro n
    have hle : integrable W d (fun a => flag (Good a ∧ τ a ≤ n)) :=
      integrable_of_bounded (K := 1) hw.2.2 hd (fun a => by by_cases h : Good a ∧ τ a ≤ n <;> simp [flag,h])
    have hgt : integrable W d (fun a => flag (Good a ∧ n < τ a)) :=
      integrable_of_bounded (K := 1) hw.2.2 hd (fun a => by by_cases h : Good a ∧ n < τ a <;> simp [flag,h])
    have hp := hle.tsum_add hgt
    have hh : (fun a => mass W d a * flag (Good a ∧ τ a ≤ n) +
        mass W d a * flag (Good a ∧ n < τ a)) = F := by
      funext a
      by_cases ha : Good a <;> by_cases hn : τ a ≤ n <;> simp [F,flag,ha,hn,Nat.not_le.mp]
    rw [hh,hsuccess] at hp
    exact hp.symm
  have hle := htotal.summable.sum_le_tsum (Finset.range k) (fun n _ =>
    by rw [hl]; exact tsum_nonneg fun a => hJnonneg a n)
  rw [htotal.tsum_eq] at hle
  have hh : ∑ n ∈ Finset.range k, (earlySuccess W d n + L n) =
      (k : ℝ) * (1 - error W d) := by
    simp only [hpart, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_add_distrib] at hh
  change (k : ℝ) * (1 - error W d) -
    (∑ n ∈ Finset.range k, earlySuccess W d n) ≤ ∑' a, G a
  linarith only [hh,hle]

theorem thresholdGap_proof (W : X → Y → ℝ) [Fintype X] : thresholdGap W := by
  intro _ hc
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with M hM
  intro n j hn hj
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hcut : (cutoff W M : ℝ) ≤ Real.log M / capacity W :=
    Nat.floor_le (div_nonneg (Real.log_nonneg hm) hc.le)
  have hcast : (n : ℝ) + 1 + (j : ℝ) = cutoff W M := by exact_mod_cast hn
  have h₁ := (le_div_iff₀ hc).mp hcut
  have h₂ := (div_le_iff₀ hc).mp hj
  rw [← hcast] at h₁
  constructor <;> nlinarith only [h₁,h₂,hc]

/-- The final estimate in Appendix E, with the uniform fixed-time bound supplied separately. -/
theorem correctTime_of_aggregate (W : X → Y → ℝ) [Fintype X]
    (hChange : changeOfMeasure W) (hAggregate : aggregate W) : correctTime W := by
  intro hw hc
  letI := hw.1
  obtain ⟨p,hp,hcap⟩ := exists_capacity_eq hw.2.2
  have ho : optimal W p := ⟨hp,hcap⟩
  obtain ⟨K,hK,hTail⟩ := hAggregate hw hc p ho
  obtain ⟨m₀,hm₀⟩ := Filter.eventually_atTop.mp hTail
  let b := max m₀ (max 2 (Nat.floor (Real.exp 1) + 1))
  refine ⟨2*K+1,b,by linarith,by dsimp [b]; omega, ?_⟩
  intro M d hM hd
  have hlog : 1 ≤ Real.log M := by
    have hM' : Nat.floor (Real.exp 1) + 1 ≤ M := by dsimp [b] at hM; omega
    have h' : Real.exp 1 ≤ (M : ℝ) := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hM')
    simpa using Real.log_le_log (Real.exp_pos 1) h'
  have hroot : 1 ≤ Real.sqrt (Real.log M) := by simpa using Real.sqrt_le_sqrt hlog
  obtain ⟨hsl,hk,hT⟩ := hm₀ M (by dsimp [b] at hM; omega)
  have hChangeSum : ∑ n ∈ Finset.range (cutoff W M), earlySuccess W d n ≤
      K * Real.sqrt (Real.log M) + K / Real.log M := by
    calc
      _ ≤ ∑ n ∈ Finset.range (cutoff W M), (tail W p d n (slack M) + Real.exp (-(slack M))) :=
        Finset.sum_le_sum fun n _ => hChange hw hc p ho M d hd n _ hsl
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact add_le_add (hT d hd).2 hk
  have hfloor : Real.log M / capacity W - 1 ≤ (cutoff W M : ℝ) := by
    unfold cutoff
    linarith only [Nat.lt_floor_add_one (Real.log M / capacity W)]
  have hgood : 1 - error W d ≤ 1 := by
    have hnn : 0 ≤ error W d := by
      exact tsum_nonneg fun a =>
        mul_nonneg (mass_nonneg hw.2.2 hd a) (by
          by_cases ha : estimate d a ≠ msg a <;> simp [flag,ha])
    linarith
  have hgood' : 0 ≤ 1 - error W d := by
    have hh : error W d ≤ 1 := by
      rw [← hd.2.2.1.tsum_eq]
      apply Summable.tsum_le_tsum _ _ hd.2.2.1.summable
      · intro a
        by_cases ha : estimate d a ≠ msg a
        · simp [flag,ha]
        · simpa [flag,ha] using mass_nonneg hw.2.2 hd a
      · exact integrable_of_bounded hw.2.2 hd (K := 1) (fun a => by
          by_cases ha : estimate d a ≠ msg a <;> simp [flag,ha])
    linarith
  have hca := (layerCake_proof W hw M d hd).2 (cutoff W M)
  have hprod := mul_le_mul_of_nonneg_right hfloor hgood'
  have hratio : K / Real.log M ≤ K := (div_le_self hK.le hlog)
  have hx := mul_le_mul_of_nonneg_left hroot (show 0 ≤ K+1 by linarith)
  rw [mul_div_assoc]
  nlinarith only [hca,hprod,hgood,hChangeSum,hratio,hx]

/-- Split the early-success event at the likelihood threshold of (267). -/
theorem changeOfMeasure_of_lawComparison (W : X → Y → ℝ) [Fintype X]
    (hLaw : lawComparison W) : changeOfMeasure W := by
  intro hw hc p hp M d hd n ξ hξ
  obtain ⟨hP,_,_,hlog,_,hEq,_,hsmall⟩ := hLaw hw hc p hp M d hd n
  let P := physicalAt W d n
  let B := fun z : Window Y M n => hit d z ∧ likelihood W p d z < (M : ℝ) * Real.exp (-ξ)
  let T := fun z : Window Y M n => Real.log M - ξ ≤ infoSum W p d z
  have hB : eventProb P B ≤ Real.exp (-ξ) := (hsmall ξ hξ).2.2
  rw [hEq]
  change eventProb P (hit d) ≤ eventProb P T + Real.exp (-ξ)
  apply le_trans _ (add_le_add_right hB (eventProb P T))
  unfold eventProb InfoTheory.prob
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : hit d z
  · by_cases hξz : likelihood W p d z < (M : ℝ) * Real.exp (-ξ)
    · simp [hz,B,hξz]; split <;> linarith only [hP.nonneg z]
    · by_cases hzero : P z = 0
      · simp [hz,hzero]
      · have hpos := lt_of_le_of_ne (hP.nonneg z) (Ne.symm hzero)
        obtain ⟨_,hidentity⟩ := hlog z hpos
        have hM : (0 : ℝ) < M := by exact_mod_cast hd.1
        have hthreshold : T z := by
          change Real.log M - ξ ≤ infoSum W p d z
          have hh := Real.log_le_log (mul_pos hM (Real.exp_pos (-ξ))) (le_of_not_gt hξz)
          rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp, hidentity] at hh
          simpa only [sub_eq_add_neg] using hh
        simp [B,hz,hξz,hthreshold]
  · simp [B,hz]
    split <;> linarith only [hP.nonneg z]

end VLF.Early
