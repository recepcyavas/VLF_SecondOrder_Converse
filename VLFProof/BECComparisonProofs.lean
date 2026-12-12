module

public import VLFProof.BECMixtureProofs
public import VLFProof.BECStoppedCountProofs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.SuccPred

/-!
# The comparisons after Theorem 3 and in Figure 1

Devassy, Durisi, Lindqvist, Yang and Dalai, ITW 2016, (2), (13), (16).
The comparisons below concern the expressions in their bounds. They use
no additional input from that paper. The attainment result uses only the
zero-error special case already used in Theorem 3.
-/
@[expose] public noncomputable section
open InfoTheory InfoTheory.CoverThomas Real
open scoped Classical
namespace VLF.BEC

/-- Equation (2) for the range x ≥ 1 used in the paper. -/
def devassyLength (x : ℝ) :=
  let b := ⌊logb 2 x⌋₊
  (b : ℝ) + 2 * (1 - (2 : ℝ) ^ ((b : ℝ) - logb 2 x))

/-- Theorem 3, equation (13), of Devassy et al. -/
def devassyUpper (M : ℕ) (δ e : ℝ) :=
  (1-e) * devassyLength M / (1-δ)

/-- Theorem 5, equation (16), of Devassy et al. -/
def devassyLower (M : ℕ) (δ e : ℝ) :=
  (1-e) * devassyLength (M * (1-e)) / (1-δ)

/-- Weight of the time-zero guessing branch. -/
def immediate (M : ℕ) (e : ℝ) := (M : ℝ) * e / (M-1 : ℝ)

private def piece (b : ℕ) (x : ℝ) := x * ((b : ℝ)+2) - (2 : ℝ)^(b+1)

private theorem devassyLength_eq {x : ℝ} (hx : 0 < x) :
    devassyLength x = (⌊logb 2 x⌋₊ : ℝ) + 2 * (1 - (2 : ℝ)^⌊logb 2 x⌋₊ / x) := by
  unfold devassyLength
  dsimp only
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_natCast,
    Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hx]

theorem devassyLength_nat {M : ℕ} (hM : 0 < M) : devassyLength M = ell M := by
  rw [devassyLength_eq (by exact_mod_cast hM)]
  have h : ⌊logb 2 M⌋₊ = k M := by simpa [k] using Real.natFloor_logb_natCast 2 M
  rw [h,ell]

private theorem piece_at_log {x : ℝ} (hx : 0 < x) :
    piece ⌊logb 2 x⌋₊ x = x * devassyLength x := by
  rw [devassyLength_eq hx,piece,pow_succ]
  field_simp
  ring

/-- Successive affine expressions differ by x − 2^(b+1), so a maximizing
index at M is floor(log₂ M). -/
private theorem piece_le_total {M : ℕ} (hM : 0 < M) (b : ℕ) :
    piece b M ≤ total M := by
  have hmax : piece (k M) M = total M := by
    have h : ⌊logb 2 M⌋₊ = k M := by simpa [k] using Real.natFloor_logb_natCast 2 M
    rw [← h,piece_at_log (by exact_mod_cast hM),devassyLength_nat hM,total]
  have step (i : ℕ) : piece (i+1) M = piece i M + M - (2:ℝ)^(i+1) := by
    unfold piece
    rw [pow_succ _ (i+1)]
    push_cast
    ring
  rw [← hmax]
  rcases le_total b (k M) with hb|hb
  · have up : MonotoneOn (fun i => piece i M) (Set.Iic (k M)) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Iic
      intro i _ _ hi
      have hp : (2:ℝ)^(i+1) ≤ M := by
        exact_mod_cast Nat.pow_le_of_le_log hM.ne' (show i+1 ≤ Nat.log 2 M from hi)
      rw [step]
      linarith only [hp]
    exact up hb (Set.mem_Iic.mpr le_rfl) hb
  · have down : AntitoneOn (fun i => piece i M) (Set.Ici (k M)) := by
      apply antitoneOn_nat_Ici_of_succ_le
      intro i hi
      have hp : (M : ℝ) < (2:ℝ)^(i+1) := by
        exact_mod_cast (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hM.ne').mp
          (show Nat.log 2 M < i+1 from Nat.lt_succ_of_le hi)
      rw [step]
      linarith only [hp]
    exact down (Set.mem_Ici.mpr le_rfl) hb hb

/-- The affine expression active at x lies below the endpoint values at
1 and M. Interpolating proves the comparison for real x, even at dyadic knots. -/
theorem devassy_chord {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (1:ℝ) M) :
    x * devassyLength x ≤ (x-1) / ((M:ℝ)-1) * total M := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hd : 0 < (M:ℝ)-1 := by linarith only [hm]
  have hp : 0 < x := zero_lt_one.trans_le hx.1
  let b := ⌊logb 2 x⌋₊
  have h1 : piece b 1 ≤ 0 := by
    have h := piece_le_total (M := 1) (by decide) b
    norm_num [total,ell,k,Nat.log_eq_zero_iff] at h
    exact h
  have h2 := piece_le_total (M := M) (by omega) b
  have hid : ((M:ℝ)-1) * piece b x = (M-x) * piece b 1 + (x-1) * piece b M := by
    unfold piece
    ring
  rw [← piece_at_log hp,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
  rw [hid]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hx.2) h1)).trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx.1))

variable {M : ℕ} {δ e : ℝ}

private theorem real_size (hM : 2 ≤ M) : 0 < (M:ℝ) ∧ 0 < (M:ℝ)-1 := by
  have h : (2:ℝ) ≤ M := by exact_mod_cast hM
  constructor <;> linarith only [h]

private theorem count_interval (hM : 2 ≤ M) (he : e ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ))) :
    (M:ℝ)*(1-e) ∈ Set.Icc (1:ℝ) M := by
  have hm := (real_size hM).1
  have ho := (div_le_iff₀ hm).mp (show 1/(M:ℝ) ≤ 1-e by linarith only [he.2])
  exact ⟨by rwa [mul_comm],mul_le_of_le_one_right hm.le (sub_le_self _ he.1)⟩

theorem immediate_facts (hM : 2 ≤ M) (he : e ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ))) :
    immediate M e ∈ Set.Icc (0:ℝ) 1 ∧ transmit M e ∈ Set.Icc (0:ℝ) 1 ∧
    1 - transmit M e = immediate M e ∧ immediate M e * (1-1/(M:ℝ)) = e ∧
    (0 < e → e < immediate M e) := by
  obtain ⟨hm,hd⟩ := real_size hM
  have hx := count_interval hM he
  have ht : transmit M e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) hd.le,(div_le_one₀ hd).mpr (sub_le_sub_right hx.2 1)⟩
  have hp : 1 - transmit M e = immediate M e := by
    unfold transmit immediate
    field_simp
    ring
  refine ⟨⟨by linarith only [ht.2,hp],by linarith only [ht.1,hp]⟩,ht,hp,?_,?_⟩
  · unfold immediate
    field_simp
  · intro he'
    exact (lt_div_iff₀ hd).mpr (by nlinarith only [he'])

theorem devassy_lower_le (hM : 2 ≤ M) (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    (he : e ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ))) : devassyLower M δ e ≤ optimum M δ e := by
  have hh := devassy_chord hM (count_interval hM he)
  have h := (mul_le_mul_iff_right₀ (real_size hM).1).mp
    (show (M:ℝ)*((1-e)*devassyLength (M*(1-e))) ≤ M*(transmit M e*ell M) by
      unfold transmit
      unfold total at hh
      convert hh using 1 <;> ring)
  rw [devassyLower,optimum,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (sub_nonneg.mpr hδ.2.le)

theorem devassy_upper_gap (hM : 2 ≤ M) (δ e : ℝ) :
    devassyUpper M δ e - optimum M δ e = e * ell M / (((M:ℝ)-1)*(1-δ)) := by
  have hd := (real_size hM).2
  rw [devassyUpper,devassyLength_nat (by omega),optimum,← mul_div_assoc,← sub_div,
    ← div_div]
  congr 1
  unfold transmit
  field_simp
  ring

theorem ell_pos (hM : 2 ≤ M) : 0 < ell M := by
  have h : 0 < (k M:ℝ) := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hM
  have hm := (real_size hM).1
  have hle : (2:ℝ)^k M ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
  have hq := sub_nonneg.mpr ((div_le_one₀ hm).mpr hle)
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (by norm_num) hq)

theorem devassy_strict (hM : 2 ≤ M) (hδ : δ ∈ Set.Ico (0:ℝ) 1)
    (he : 0 < e) : optimum M δ e < devassyUpper M δ e := by
  apply sub_pos.mp
  rw [devassy_upper_gap hM]
  exact div_pos (mul_pos he (ell_pos hM)) (mul_pos (real_size hM).2 (sub_pos.mpr hδ.2))


/-- Both quoted bounds are equal to (52) at zero error. -/
theorem devassy_zero (hM : 2 ≤ M) (δ : ℝ) :
    devassyLower M δ 0 = optimum M δ 0 ∧ devassyUpper M δ 0 = optimum M δ 0 ∧
    optimum M δ 0 = ell M / (1-δ) := by
  have hd := (real_size hM).2
  simp [devassyLower,devassyUpper,devassyLength_nat (show 0 < M by omega),
    optimum,transmit,div_self hd.ne']

/-- Multiplying each of the three curves by 1 − δ removes δ. -/
theorem normalized_curves (M : ℕ) (hδ : δ ∈ Set.Ico (0:ℝ) 1) (e : ℝ) :
    (1-δ)*devassyLower M δ e = (1-e)*devassyLength (M*(1-e)) ∧
    (1-δ)*optimum M δ e = transmit M e * ell M ∧
    (1-δ)*devassyUpper M δ e = (1-e)*devassyLength M := by
  have h := (sub_pos.mpr hδ.2).ne'
  unfold devassyLower optimum devassyUpper
  rw [← mul_div_assoc (transmit M e)]
  exact ⟨mul_div_cancel₀ _ h,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h⟩

theorem ell_power_two (j : ℕ) : ell (2^j) = j := by
  rw [ell,k,Nat.log_pow (by decide : 1 < 2)]
  push_cast
  rw [div_self (by positivity),sub_self,mul_zero,add_zero]

private theorem two_pow_ge_two {j : ℕ} (hj : 1 ≤ j) : 2 ≤ (2:ℕ)^j := by
  simpa only [pow_one] using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj

theorem zero_error_power_two {j : ℕ} (hj : 1 ≤ j) (δ : ℝ) :
    optimum (2^j) δ 0 = (j:ℝ) / (1-δ) := by
  rw [(devassy_zero (two_pow_ge_two hj) δ).2.2,ell_power_two]

theorem normalized_power_gap {j : ℕ} (hj : 1 ≤ j)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) (e : ℝ) :
    (1-δ)*devassyUpper (2^j) δ e - (1-δ)*optimum (2^j) δ e =
      j*e / ((2:ℝ)^j-1) := by
  rw [← mul_sub,devassy_upper_gap (two_pow_ge_two hj),ell_power_two,← div_div]
  rw [mul_div_cancel₀ _ (sub_pos.mpr hδ.2).ne',mul_comm e]
  push_cast
  rfl

/-- Figure 1(b), inset. No floating-point subtraction is used. -/
theorem figure_inset (hδ : δ ∈ Set.Ico (0:ℝ) 1) (e : ℝ) :
    (1-δ)*devassyUpper (2^100) δ e - (1-δ)*optimum (2^100) δ e =
      100*e / ((2:ℝ)^100-1) := by
  exact_mod_cast normalized_power_gap (j := 100) (by decide) hδ e

/-- The stop event at time zero depends only on the seed. -/
theorem stop_zero_probability {S : ℕ} {d : Scheme Bool Erased M S}
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hd : regular (bec δ) d) :
    prob (bec δ) d (fun a => τ a = 0) =
      ∑ u, if first d 0 u Fin.elim0 then d.seed u else 0 := by
  have hw := bec_isChannel hδ.1 hδ.2.le
  have hm : (0:ℝ) < M := by exact_mod_cast hd.1
  have hs : integrable (bec δ) d (fun a => flag (τ a = 0)) :=
    integrable_of_bounded hw hd (K := 1) (fun a => by unfold flag; split <;> norm_num)
  unfold prob avg
  rw [seed_tsum hs]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tsum_time_zero (fun a ha => by
    change _ * flag (a.1 = 0) = 0
    rw [flag,ite_eq_right ha.ne',mul_zero])]
  change (∑ m : Fin M, mass (bec δ) d ⟨0,(u,m),Fin.elim0⟩ * flag ((0:ℕ) = 0)) = _
  by_cases hu : first d 0 u Fin.elim0
  · simp [mass,seedAt,hu,flag,fbLaw,prior,prodDist,uniformPMF]
    field_simp
  · simp [mass,seedAt,hu]

/-- With two or more messages, a positive-mass seed that stops at zero
makes an error on at least one message of positive prior probability. -/
theorem no_zero_error_initial_halt {S : ℕ} {d : Scheme Bool Erased M S}
    (hM : 2 ≤ M) (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hd : regular (bec δ) d)
    (he : error (bec δ) d = 0) (u : Fin S)
    (hu : first d 0 u Fin.elim0) : d.seed u = 0 := by
  have hw := bec_isChannel hδ.1 hδ.2.le
  have hm := (real_size hM).1
  have : Nontrivial (Fin M) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; exact hM)
  obtain ⟨m,hm'⟩ := exists_ne (d.dec 0 u Fin.elim0)
  let a : Atom Erased M S := ⟨0,(u,m),Fin.elim0⟩
  let f := fun a : Atom Erased M S => mass (bec δ) d a * flag (estimate d a ≠ msg a)
  have hf : Summable f := integrable_of_bounded hw hd
    (f := fun a => flag (estimate d a ≠ msg a)) (K := 1)
    (fun a => by unfold flag; split <;> norm_num)
  have hnn (b : Atom Erased M S) : 0 ≤ f b :=
    mul_nonneg (mass_nonneg hw hd b) (by unfold flag; split <;> norm_num)
  have hle : f a ≤ 0 := (hf.le_tsum a (fun b _ => hnn b)).trans_eq he
  have ha : f a = d.seed u * (1/(M:ℝ)) := by
    simp [f,a,estimate,msg,flag,seedAt,hm'.symm,mass,hu,fbLaw,prior,prodDist,uniformPMF]
  rw [ha] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_left hle (by positivity)) (hd.2.1.nonneg u)

/-- The guessing branch accounts for all time-zero mass of the mixture. -/
theorem addGuess_stop_zero {d : Scheme Bool Erased M 2} (hM : 2 ≤ M)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hd : regular (bec δ) d)
    (he : error (bec δ) d = 0) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (g : Fin M) :
    prob (bec δ) (addGuess d q g) (fun a => τ a = 0) = 1-q := by
  have hc := (addGuess_performance hδ hd he hq g).1
  rw [stop_zero_probability hδ hc,Fin.sum_univ_castSucc]
  have hlast : first (addGuess d q g) 0 (Fin.last 2) Fin.elim0 :=
    ⟨by simp only [addGuess,Fin.lastCases_last], fun i => Fin.elim0 i⟩
  have hz (u : Fin 2) : (if first (addGuess d q g) 0 u.castSucc Fin.elim0
      then (addGuess d q g).seed u.castSucc else 0) = 0 := by
    split
    · rename_i hu
      have h : first d 0 u Fin.elim0 := by simpa [first,addGuess] using hu
      simp [addGuess,no_zero_error_initial_halt hM hδ hd he u h]
    · rfl
  rw [ite_eq_left hlast,Finset.sum_eq_zero (fun u _ => hz u),zero_add]
  simp only [addGuess,Fin.lastCases_last]


/-- The zero-error branch attains its bound. Every choice of q then has
the specified probability of using no channel symbols. -/
theorem guessing_family (hz : devassyZeroInput) (hM : 2 ≤ M)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) :
    ∃ d : Scheme Bool Erased M 2, regular (bec δ) d ∧ error (bec δ) d = 0 ∧
      mean (bec δ) d = ell M / (1-δ) ∧
      ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ g : Fin M,
        regular (bec δ) (addGuess d q g) ∧
        prob (bec δ) (addGuess d q g) (fun a => τ a = 0) = 1-q ∧
        error (bec δ) (addGuess d q g) = (1-q)*(1-1/(M:ℝ)) ∧
        mean (bec δ) (addGuess d q g) = q*(ell M/(1-δ)) := by
  obtain ⟨d,hd,he,ht⟩ := hz M hM δ hδ
  have hm := (real_size hM).1
  have hc : (0:ℝ) ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ)) :=
    ⟨le_rfl,sub_nonneg.mpr ((div_le_one₀ hm).mpr (by linarith only [(real_size hM).2]))⟩
  have hmin := ((minimumLength_of_stoppedCount hz guessMixture_proof stoppedCount_proof
    M hM δ hδ 0).1 hc).2
  let g : Fin M := ⟨0,hd.1⟩
  obtain ⟨hr,he',ht'⟩ := addGuess_performance hδ hd he (q := 1) (by norm_num) g
  have hle := hmin (show mean (bec δ) d ∈ lengths M δ 0 from
    ⟨addGuess d 1 g,hr,by simp [he'],by simpa using ht'⟩)
  rw [(devassy_zero hM δ).2.2] at hle
  have heq := le_antisymm ht hle
  refine ⟨d,hd,he,heq,fun q hq i => ?_⟩
  obtain ⟨hr',hee,htt⟩ := addGuess_performance hδ hd he hq i
  exact ⟨hr',addGuess_stop_zero hM hδ hd he hq i,hee,by rwa [heq] at htt⟩

/-- Both time-zero choices use the same transmitting branch. Their different
error probabilities explain the improvement in (52). -/
def devassyComparison : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ δ ∈ Set.Ico (0:ℝ) 1, ∀ e ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ)),
    IsLeast (lengths M δ e) (optimum M δ e) ∧
    devassyLower M δ e ≤ optimum M δ e ∧
    optimum M δ e ≤ devassyUpper M δ e ∧
    devassyUpper M δ e - optimum M δ e = e * ell M / (((M:ℝ)-1)*(1-δ)) ∧
    (0 < e → optimum M δ e < devassyUpper M δ e ∧ e < immediate M e) ∧
    1 - transmit M e = immediate M e ∧
    ∃ (d : Scheme Bool Erased M 2) (g : Fin M),
      regular (bec δ) d ∧ error (bec δ) d = 0 ∧
      let old := addGuess d (1-e) g
      let exactCode := addGuess d (transmit M e) g
      regular (bec δ) old ∧
      prob (bec δ) old (fun a => τ a = 0) = e ∧
      error (bec δ) old = e*(1-1/(M:ℝ)) ∧
      mean (bec δ) old = devassyUpper M δ e ∧
      regular (bec δ) exactCode ∧
      prob (bec δ) exactCode (fun a => τ a = 0) = immediate M e ∧
      error (bec δ) exactCode = e ∧
      mean (bec δ) exactCode = optimum M δ e

theorem devassyComparison_proof (hz : devassyZeroInput) : devassyComparison := by
  intro M hM δ hδ e he
  have hmin := (minimumLength_of_stoppedCount hz guessMixture_proof stoppedCount_proof
    M hM δ hδ e).1 he
  have hu : optimum M δ e ≤ devassyUpper M δ e := by
    rcases he.1.eq_or_lt with h|h
    · subst e
      exact (devassy_zero hM δ).2.1.symm.le
    · exact (devassy_strict hM hδ h).le
  obtain ⟨_,hq,hp,herr,hstrict⟩ := immediate_facts hM he
  refine ⟨hmin,devassy_lower_le hM hδ he,hu,devassy_upper_gap hM δ e,
    fun h => ⟨devassy_strict hM hδ h,hstrict h⟩,hp,?_⟩
  obtain ⟨d,hd,h0,_,hfamily⟩ := guessing_family hz hM hδ
  let g : Fin M := ⟨0,hd.1⟩
  have he1 : e ≤ 1 := he.2.trans (sub_le_self _ (by positivity))
  have hq' : 1-e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr he1,sub_le_self _ he.1⟩
  obtain ⟨ha,ha0,hae,hat⟩ := hfamily _ hq' g
  obtain ⟨hb,hb0,hbe,hbt⟩ := hfamily _ hq g
  rw [sub_sub_cancel] at ha0 hae
  rw [hp,herr] at hbe
  refine ⟨d,g,hd,h0,ha,ha0,hae,?_,hb,hb0.trans hp,hbe,hbt⟩
  rw [hat,devassyUpper,devassyLength_nat (by omega),mul_div_assoc]

/-- The zero-error power-of-two value as an attained operational minimum. -/
theorem power_two_minimum (hz : devassyZeroInput) {j : ℕ} (hj : 1 ≤ j)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) :
    IsLeast (lengths (2^j) δ 0) ((j:ℝ) / (1-δ)) := by
  have hM := two_pow_ge_two hj
  obtain ⟨hm,hd⟩ := real_size hM
  have he : (0:ℝ) ∈ Set.Icc (0:ℝ) (1-1/((2^j:ℕ):ℝ)) :=
    ⟨le_rfl,sub_nonneg.mpr ((div_le_one₀ hm).mpr (by linarith only [hd]))⟩
  rw [← zero_error_power_two hj]
  exact (devassyComparison_proof hz _ hM δ hδ 0 he).1

/-- Both branches of Theorem 3 as a single partial function. The returned
pair gives the probability of transmitting and the attained minimum mean.
The affine coefficient from (52) is evaluated only on its closed interval. -/
def checkedSolution (M : ℕ) (δ e : ℝ) : Option (ℝ × ℝ) :=
  if 2 ≤ M ∧ δ ∈ Set.Ico (0:ℝ) 1 ∧ e ∈ Set.Icc (0:ℝ) 1 then
    if e ≤ 1-1/(M:ℝ) then some (transmit M e, optimum M δ e) else some (0,0)
  else none

theorem checkedSolution_domain :
    (checkedSolution M δ e).isSome = true ↔
      2 ≤ M ∧ δ ∈ Set.Ico (0:ℝ) 1 ∧ e ∈ Set.Icc (0:ℝ) 1 := by
  unfold checkedSolution
  split
  · rename_i h
    split <;> simp [h]
  · rename_i h
    exact iff_of_false (by decide) h

theorem checkedSolution_spec (hz : devassyZeroInput) {q t : ℝ}
    (h : checkedSolution M δ e = some (q,t)) :
    q ∈ Set.Icc (0:ℝ) 1 ∧ (1-q)*(1-1/(M:ℝ)) ≤ e ∧
    t = q*(ell M/(1-δ)) ∧ IsLeast (lengths M δ e) t := by
  obtain ⟨hM,hδ,he⟩ := checkedSolution_domain.mp (by rw [h]; rfl)
  have hmin := minimumLength_of_stoppedCount hz guessMixture_proof stoppedCount_proof M hM δ hδ e
  rw [checkedSolution,ite_eq_left ⟨hM,hδ,he⟩] at h
  split at h
  · rename_i hlo
    cases h
    have hr : e ∈ Set.Icc (0:ℝ) (1-1/(M:ℝ)) := ⟨he.1,hlo⟩
    obtain ⟨_,hq,hi,herr,_⟩ := immediate_facts hM hr
    exact ⟨hq,by rw [hi,herr],rfl,hmin.1 hr⟩
  · rename_i hhi
    cases h
    have hle := le_of_not_ge hhi
    exact ⟨⟨le_rfl,zero_le_one⟩,by simpa using hle,by rw [zero_mul],hmin.2 ⟨hle,he.2⟩⟩

end VLF.BEC

