module

public import VLFProof.ThresholdProofs
public import VLFProof.CodeProofs
public import InfoTheoryLib.Books.CoverThomas.Chapter7
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Constructions illustrating the comments following Theorem 2. -/
@[expose] public noncomputable section
open InfoTheory InfoTheory.CoverThomas Real Filter
open scoped Classical Topology
namespace VLF.StructureExamples

variable {X Y : Type} {M : ℕ}

/-- Send a fixed input first. Discard the corresponding output at both ends. -/
def delay (x : X) (d : Code X Y M) : Code X Y M where
  seed := d.seed
  enc
    | 0, _, _ => x
    | n+1, v, y => d.enc n v (Fin.tail y)
  halt
    | 0, _, _ => False
    | n+1, u, y => d.halt n u (Fin.tail y)
  dec
    | 0, u, _ => d.dec 0 u Fin.elim0
    | n+1, u, y => d.dec n u (Fin.tail y)

theorem delay_first (x : X) (d : Code X Y M) (n : ℕ) (u : Fin 3) (y : Hist Y (n+1)) :
    first (delay x d) (n+1) u y ↔ first d n u (Fin.tail y) := by
  constructor
  · exact fun h => ⟨h.1,fun i => h.2 i.succ⟩
  · intro h
    refine ⟨h.1,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact fun h0 => h0
    | succ i => exact h.2 i

theorem delay_prefix (W : X → Y → ℝ) (x : X) (d : Code X Y M) (n : ℕ)
    (v : Fin 3 × Fin M) (y : Hist Y (n+1)) :
    fbLaw (prior (delay x d)) W (delay x d).enc (n+1) (v,y) =
      W x (y 0) * fbLaw (prior d) W d.enc n (v,Fin.tail y) := by
  induction n with
  | zero =>
    change prior d v * W x (y 0) = W x (y 0) * prior d v
    exact mul_comm _ _
  | succ n ih =>
    rw [fbLaw,ih,Fin.tail_init_eq_init_tail]
    conv_rhs => rw [fbLaw]
    rw [mul_assoc]
    rfl

private def prepend (v : Y × Atom Y M 3) : Atom Y M 3 :=
  ⟨v.2.1+1,v.2.2.1,Fin.cons v.1 v.2.2.2⟩

private def strip : Atom Y M 3 → Option (Y × Atom Y M 3)
  | ⟨0,_,_⟩ => none
  | ⟨n+1,v,y⟩ => some (y 0,⟨n,v,Fin.tail y⟩)

private theorem prepend_injective : Function.Injective (prepend (Y := Y) (M := M)) := by
  have h (v : Y × Atom Y M 3) : strip (prepend v) = some v := by
    rcases v with ⟨b,n,q,y⟩
    simp [prepend,strip]
  intro v v' hv
  exact Option.some.inj ((h v).symm.trans ((congrArg strip hv).trans (h v')))

private theorem delay_mass (W : X → Y → ℝ) (x : X) (d : Code X Y M)
    (b : Y) (a : Atom Y M 3) :
    mass W (delay x d) (prepend (b,a)) = W x b * mass W d a := by
  rcases a with ⟨n,v,y⟩
  simp only [prepend,mass,seedAt,delay_first,delay_prefix,Fin.tail_cons,Fin.cons_zero]
  by_cases h : first d n v.1 y <;> simp [h]

variable [Fintype Y] {W : X → Y → ℝ} {d : Code X Y M}

private theorem delay_sum (hW : IsChannel W) (hd : regular W d) (x : X)
    (g f : Atom Y M 3 → ℝ) (hf : ∀ a, 0 ≤ f a)
    (hg : ∀ b a, g (prepend (b,a)) = f a)
    {c : ℝ} (hs : HasSum (fun a => mass W d a * f a) c) :
    HasSum (fun a => mass W (delay x d) a * g a) c := by
  apply (prepend_injective.hasSum_iff ?_).mp
  · let F := fun v : Y × Atom Y M 3 => W x v.1 * (mass W d v.2 * f v.2)
    have he : ((fun a => mass W (delay x d) a * g a) ∘ prepend) = F := by
      funext v
      rcases v with ⟨b,a⟩
      rw [Function.comp_apply,delay_mass,hg,mul_assoc]
    rw [he]
    have hF : Summable F := (summable_prod_of_nonneg (fun v => mul_nonneg
      ((hW x).nonneg v.1) (mul_nonneg (mass_nonneg hW hd v.2) (hf v.2)))).mpr
      ⟨fun b => hs.summable.mul_left (W x b),Summable.of_finite⟩
    apply hF.hasSum_iff.mpr
    rw [hF.tsum_prod,tsum_fintype]
    simp only [F,tsum_mul_left,hs.tsum_eq,← Finset.sum_mul,(hW x).sum_eq_one,one_mul]
  · rintro ⟨n,v,y⟩ ha
    cases n with
    | zero =>
      have h : ¬ first (delay x d) 0 v.1 y := fun h => h.1
      simp [mass,seedAt,h]
    | succ n =>
      exact False.elim (ha ⟨(y 0,⟨n,v,Fin.tail y⟩),by simp [prepend]⟩)

/-- One unit of extra mean time, unchanged decoding error and no time-zero atom. -/
theorem delay_valid (hW : IsChannel W) {N e : ℝ} (hd : valid W d N e) (x : X) :
    valid W (delay x d) (N+1) e ∧
    mean W (delay x d) = mean W d + 1 ∧ error W (delay x d) = error W d ∧
    prob W (delay x d) (fun a => τ a = 0) = 0 := by
  have hr := hd.2.2.1
  have hm : HasSum (mass W (delay x d)) 1 := by
    simpa only [mul_one] using delay_sum hW hr x (fun _ => 1) (fun _ => 1)
      (fun _ => zero_le_one) (fun _ _ => rfl) (c := 1)
      (by simpa only [mul_one] using hr.2.2.1)
  have ht : HasSum (fun a => mass W (delay x d) a * (τ a:ℝ)) (mean W d+1) := by
    apply delay_sum hW hr x _ (fun a => (τ a:ℝ)+1) (fun _ => by positivity)
      (fun b a => by simp [prepend,τ])
    simpa only [mul_add,mul_one,mean,avg] using hr.2.2.2.hasSum.add hr.2.2.1
  have he : error W (delay x d) = error W d := by
    have hi : integrable W d (fun a => flag (estimate d a ≠ msg a)) :=
      integrable_of_bounded hW hr (K := 1) (fun a => by unfold flag; split <;> norm_num)
    exact (delay_sum hW hr x _ (fun a => flag (estimate d a ≠ msg a))
      (fun _ => by unfold flag; split <;> norm_num)
      (fun b a => by simp [estimate,msg,seedAt,prepend,delay]) hi.hasSum).tsum_eq
  have hlen : mean W (delay x d) = mean W d+1 := ht.tsum_eq
  refine ⟨⟨add_pos hd.1 zero_lt_one,hd.2.1,⟨hr.1,hr.2.1,hm,ht.summable⟩,
    hlen.trans_le (add_le_add_left hd.2.2.2.1 1),he.trans_le hd.2.2.2.2⟩,hlen,he,?_⟩
  unfold prob avg
  refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
  rintro ⟨n,v,y⟩
  cases n with
  | zero =>
    have h : ¬ first (delay x d) 0 v.1 y := fun h => h.1
    simp [mass,seedAt,h]
  | succ n => simp [τ,flag]

def delayedFamily (x : X) (s : Family X Y) : Family X Y :=
  ⟨fun j => s.N j + 1,s.M,fun j => delay x (s.code j)⟩

/-- A first-order optimal family can always be replaced by one in which
every sample uses at least one channel symbol. -/
theorem delay_firstOrder [Fintype X] {s : Family X Y} {e : ℝ} (h : firstOrder W e s) (x : X) :
    firstOrder W e (delayedFamily x s) ∧
      ∀ j, prob W ((delayedFamily x s).code j) (fun a => τ a = 0) = 0 := by
  obtain ⟨hw,hC,he,hvalid,hN,hr⟩ := h
  have ht (j : ℕ) := delay_valid hw.2.2 (hvalid j) x
  refine ⟨⟨hw,hC,he,fun j => (ht j).1,tendsto_atTop_add_const_right _ 1 hN,?_⟩,
    fun j => (ht j).2.2.2⟩
  have hden : Tendsto (fun j => 1 + (s.N j)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp hN).const_add (1:ℝ)
  have hratio := hr.div hden one_ne_zero
  rw [div_one] at hratio
  refine hratio.congr fun j => ?_
  change log (s.M j) / s.N j / (1 + (s.N j)⁻¹) = log (s.M j) / (s.N j + 1)
  rw [div_div,mul_add,mul_one,mul_inv_cancel₀ (hvalid j).1.ne']


/-- Four repetitions of the message bit. The prescribed decoder is constant,
which keeps the finite example's error exactly one half. Replacing it by MAP
does not change any pre-use posterior or the stopping rule. -/
def repetition : Code Bool Bool 2 where
  seed u := if u = 0 then 1 else 0
  enc _ v _ := decide (v.2 = 1)
  halt n _ _ := n = 4
  dec _ _ _ := 0

private theorem first_four (u : Fin 3) (y : Hist Bool 4) :
    first repetition 4 u y := ⟨rfl, fun i h => i.isLt.ne h⟩

private theorem repeat_seed : IsPMF repetition.seed := by
  exact ⟨fun i => by simp [repetition]; split <;> norm_num,by simp [repetition]⟩

private theorem repeat_mass {B : Bool → Bool → ℝ} (hB : IsChannel B) (f : Fin 2 → ℝ) :
    HasSum (fun a => mass B repetition a * f (msg a)) (∑ m, uniformPMF (Fin 2) m * f m) := by
  let J : Fin 2 × (Fin 3 × Hist Bool 4) → Atom Bool 2 3 :=
    fun v => ⟨4,(v.2.1,v.1),v.2.2⟩
  have hinj : Function.Injective J := by
    rintro ⟨m,u,y⟩ ⟨m',u',y'⟩ h
    cases h
    rfl
  apply (hinj.hasSum_iff ?_).mp
  · refine (show Summable ((fun a => mass B repetition a * f (msg a)) ∘ J) from
      Summable.of_finite).hasSum_iff.mpr ?_
    rw [tsum_fintype,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro m _
    have ht (z : Fin 3 × Hist Bool 4) :
        mass B repetition (J (m,z)) = uniformPMF (Fin 2) m * observation B repetition 4 m z := by
      simp only [J,mass,seedAt,ite_eq_left (first_four z.1 z.2),joint_law_factor]
    simp only [Function.comp_apply,ht]
    change (∑ z, uniformPMF (Fin 2) m * observation B repetition 4 m z * f m) = _
    rw [← Finset.sum_mul,← Finset.mul_sum,
      (observation_isChannel hB repeat_seed 4 m).sum_eq_one,mul_one]
  · rintro ⟨n,⟨u,m⟩,y⟩ ha
    have hn : ¬ first repetition n u y := by
      intro h
      have he : n = 4 := h.1
      subst n
      exact ha ⟨(m,u,y),rfl⟩
    simp [mass,seedAt,hn]

theorem repetition_valid {B : Bool → Bool → ℝ} (hB : IsChannel B) :
    valid B repetition 4 (1/2) := by
  have hs : HasSum (mass B repetition) 1 := by
    simpa [uniformPMF,Fin.sum_univ_two] using repeat_mass hB (fun _ => 1)
  have ht : HasSum (fun a => mass B repetition a * (τ a:ℝ)) 4 := by
    have hs' : HasSum (fun a => mass B repetition a * 4) (4:ℝ) := by simpa using hs.mul_right (4:ℝ)
    refine hs'.congr_fun ?_
    intro a
    by_cases h : first repetition a.1 (seedAt a) a.2.2
    · have h4 : τ a = 4 := h.1
      simp [h4]
    · simp [mass,h]
  have he : error B repetition = 1/2 := by
    have he' := (repeat_mass hB (fun m => flag (0 ≠ m))).tsum_eq
    change (∑' a, mass B repetition a * flag (0 ≠ msg a)) = _
    rw [he']
    norm_num [Fin.sum_univ_two,uniformPMF,flag]
  exact ⟨by norm_num,by norm_num,⟨by decide,repeat_seed,hs,ht.summable⟩,ht.tsum_eq.le,he.le⟩

/-- The successive observations begin with 0, 1, 0. -/
def word (n : ℕ) : Hist Bool n := fun i => decide (i.val = 1)

private theorem repeat_rho {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    rho (bsc q) repetition 1 0 (word 1) 0 = 1-q ∧
    (∀ m, rho (bsc q) repetition 2 0 (word 2) m = 1/2) ∧
    rho (bsc q) repetition 3 0 (word 3) 0 = 1-q := by
  have hq' : 0 < 1-q := sub_pos.mpr hu
  refine ⟨?_,fun m => ?_,?_⟩
  · norm_num [rho,posterior,uniformPMF,outDist,Fin.sum_univ_two,observation,
      fbLaw,repetition,word,bsc,Fin.init,Fin.last]
    split
    · linarith
    · field_simp
      ring
  · fin_cases m <;>
      norm_num [rho,posterior,uniformPMF,outDist,Fin.sum_univ_two,observation,
        fbLaw,repetition,word,bsc,Fin.init,Fin.last] <;>
      intro h <;> field_simp <;> ring
  · norm_num [rho,posterior,uniformPMF,outDist,Fin.sum_univ_two,observation,
      fbLaw,repetition,word,bsc,Fin.init,Fin.last]
    split
    · rename_i h
      exfalso
      exact (ne_of_gt (by positivity)) h
    · field_simp
      ring

private theorem repeat_positive {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    0 < mass (bsc q) repetition ⟨4,(0,0),word 4⟩ := by
  have hp : 0 < 1-q := sub_pos.mpr hu
  rw [mass]
  split
  · norm_num [fbLaw,prior,prodDist,uniformPMF,repetition,word,bsc,Fin.init,Fin.last]
    positivity
  · rename_i h
    exact False.elim (h (first_four 0 (word 4)))


/-- High at the next use, with the stop condition checked before that use. -/
def highAt (B : Bool → Bool → ℝ) (r : ℝ) (a : Atom Bool 2 3) (n : ℕ) : Prop :=
  ∃ h : n < a.1, high r (rho B repetition n (seedAt a) (VLF.take h.le a.2.2))

/-- Uses two and four are in the high regime, with use three outside it. -/
def separated (B : Bool → Bool → ℝ) (r : ℝ) (a : Atom Bool 2 3) : Prop :=
  3 < τ a ∧ highAt B r a 1 ∧ ¬ highAt B r a 2 ∧ highAt B r a 3

theorem separated_positive {q r : ℝ} (hq : 0 < q) (hqr : q < r) (hr : r ≤ 1/2) :
    mainChannel (bsc q) ∧ valid (bsc q) repetition 4 (1/2) ∧
      0 < prob (bsc q) repetition (separated (bsc q) r) := by
  have hu : q < 1 := by linarith
  have hB := bsc_isChannel hq.le hu.le
  have hpos (x y : Bool) : 0 < bsc q x y := by unfold bsc; split <;> linarith
  have hc : 0 < capacity (bsc q) := by
    rw [(capacity_bsc hq.le hu.le).1]
    exact sub_pos.mpr (binEntropy_lt_log_two.mpr (by norm_num; linarith))
  have hfin : finiteCOne (bsc q) := (finiteCOne_iff_sameSupport _).mpr
    (fun _ j y h => False.elim ((hpos j y).ne' h))
  have hvalid := repetition_valid hB
  refine ⟨⟨⟨inferInstance,inferInstance,hB⟩,hc,hfin⟩,hvalid,?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := repeat_rho hq hu
  let a : Atom Bool 2 3 := ⟨4,(0,0),word 4⟩
  have hhigh (p : Fin 2 → ℝ) (hp : p 0 = 1-q) : high r p := by
    have hpeak : p 0 ≤ peak p := le_csSup (Set.finite_range _).bddAbove ⟨0,rfl⟩
    exact lt_of_lt_of_le (by rw [hp]; linarith) hpeak
  have hlow : ¬ high r (rho (bsc q) repetition 2 0 (word 2)) := by
    unfold high peak
    apply not_lt_of_ge
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m,rfl⟩
    rw [h₂]
    linarith only [hr]
  have hsep : separated (bsc q) r a :=
    ⟨by decide,⟨by decide,hhigh _ h₁⟩,fun h => hlow h.choose_spec,⟨by decide,hhigh _ h₃⟩⟩
  let P := separated (bsc q) r
  have hi : integrable (bsc q) repetition (fun b => flag (P b)) :=
    integrable_of_bounded hB hvalid.2.2.1 (K := 1) (fun b => by unfold flag; split <;> norm_num)
  have hle := hi.le_tsum a (fun b _ =>
    mul_nonneg (mass_nonneg hB hvalid.2.2.1 b) (show 0 ≤ flag (P b) by unfold flag; split <;> norm_num))
  apply lt_of_lt_of_le _ hle
  change 0 < mass (bsc q) repetition a * flag (P a)
  rw [flag,ite_eq_left (show P a from hsep),mul_one]
  exact repeat_positive hq hu

/-- A finite-code example for each admissible radius. The channel may depend on r. -/
theorem separated_example {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) :
    ∃ q ∈ Set.Ioo (0:ℝ) (1/2), mainChannel (bsc q) ∧
      valid (bsc q) repetition 4 (1/2) ∧ 0 < prob (bsc q) repetition (separated (bsc q) r) := by
  have h : 0 < r/2 := half_pos hr.1
  have hl := half_lt_self hr.1
  exact ⟨r/2,⟨h,hl.trans_le hr.2⟩,separated_positive h hl hr.2⟩

/-- Specialize the finite example to the threshold used in Theorem 2(b).
The channel and code in the existential statement are chosen at each budget. -/
theorem separated_at_radius : ∀ᶠ N : ℝ in atTop,
    ∃ q ∈ Set.Ioo (0:ℝ) (1/2), mainChannel (bsc q) ∧
      valid (bsc q) repetition N (1/2) ∧
      0 < prob (bsc q) repetition (separated (bsc q) (radius (log N))) := by
  have hr : ∀ᶠ a : ℝ in atTop, radius a ∈ Set.Ioc (0:ℝ) (1/2) := by
    filter_upwards [radius_eventually_pos,radius_tendsto_zero.eventually
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with a h₁ h₂
    exact ⟨h₁,h₂.le⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),tendsto_log_atTop.eventually hr] with N hN h
  obtain ⟨q,hq,hw,hv,hp⟩ := separated_example h
  exact ⟨q,hq,hw,⟨hv.1.trans_le hN,hv.2.1,hv.2.2.1,hv.2.2.2.1.trans hN,hv.2.2.2.2⟩,hp⟩

end VLF.StructureExamples

