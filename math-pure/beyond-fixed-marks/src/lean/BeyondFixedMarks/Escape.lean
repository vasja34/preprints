module

public import BeyondFixedMarks.Rescaling

@[expose] public section

/-! A lattice in the integral-word closure escaping every fixed rescaling. -/

noncomputable section
namespace BeyondFixedMarks.Escape
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open BeyondFixedMarks.Local IntegralRealization Matrix

open ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open FiniteMassSubmoduleSystem

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def massAt (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1) / (k+1 : ℝ)

theorem mass_interval (k : ℕ) : 0 < massAt k ∧ massAt k < 1 := by
  unfold massAt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  exact lt_of_lt_of_le (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
    (by simp)

/-- One real Gaussian label for each stage, before the input and the prime. -/
def piece (k : ℕ) : Form Unit :=
  gauge (MinimalSystems.all_sizes (massAt k) (mass_interval k).1 (mass_interval k).2).choose

theorem piece_rank (k : ℕ) : num A (piece k) = massAt k :=
  (MinimalSystems.all_sizes (massAt k) (mass_interval k).1 (mass_interval k).2).choose_spec A

def step (k : ℕ) : Script Unit :=
  ⟨.move ((-((k+1 : ℕ) : ℤ)) : ℤ) (.seed (k+1) (piece k)),
    .move (-((k+1 : ℕ) : ℤ)) (.seed (k+1) (piece k))⟩

abbrev unitAt := (place A p).o.pow Unit
abbrev stage (k : ℕ) := valAt A p (step k)

theorem shifted_step (k : ℕ) :
    (place A p).scale (k+1 : ℕ) (stage A p k) =
      tube A p (k+1) (A.realize p (ev A (piece k))) := by
  unfold stage valAt step
  dsimp only
  rw [Word.run,Rat.cast_intCast,Int.cast_neg,Int.cast_natCast,
    ← ClosedSubmoduleSystem.single_eq_mul _ _ ((Word.seed (k+1) (piece k)).marked A p),
    add_neg_cancel,s_identity ((Word.seed (k+1) (piece k)).marked A p)]
  rfl

theorem unit_le_stage (k : ℕ) : unitAt A p ≤ stage A p k := by
  apply (monotone_in_proof (k+1 : ℕ) h_ss_identity_mem ((step k).val.marked A p)).mp
  rw [shifted_step]
  exact le_sup_right

theorem crosses (k : ℕ) :
    ¬ stage A p k ≤ (place A p).scale (-(k : ℝ)) (unitAt A p) := by
  intro le
  have v := (monotone_in_proof (k+1 : ℕ) ((step k).val.marked A p)
    ((place A p).scale_mem_C _ _ h_ss_identity_mem)).mpr le
  rw [shifted_step, ← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,
    Nat.cast_succ, add_right_comm, add_neg_cancel, zero_add] at v
  have h := le_trans (show A.realize p (ev A (piece k)) ≤
    tube A p (k+1) (A.realize p (ev A (piece k))) from le_sup_left) v
  have t := (A.isPure_and_localRank_eq_rank p (ev A (piece k))).2
  change ((place A p).rel _ _).toReal = num A (piece k) at t
  rw [(place A p).rel_eq_zero_of_le h, ENNReal.toReal_zero, piece_rank] at t
  exact (mass_interval k).1.ne t

theorem height (k : ℕ) : (step k).val.height A p = (1/2 : ℝ)^(k+1) := by
  unfold step
  dsimp only
  rw [Word.offset,Word.closed_form,piece_rank,Rat.cast_intCast,Int.cast_neg,
    Int.cast_natCast,Fintype.card_unit,Nat.cast_one,Nat.cast_succ,massAt]
  field_simp
  ring

theorem cost (k : ℕ) :
    (place A p).rel (stage A p k) (unitAt A p) = ENNReal.ofReal ((1/2 : ℝ)^(k+1)) := by
  have g := (step k).val.lat A p
  have h := (place A p).pow_mem Unit
  rw [← ENNReal.ofReal_toReal (rel_distinct_s_membership g h),
    rel_identity_unit_translation g h, sup_eq_left.mpr (unit_le_stage A p k)]
  change ENNReal.ofReal ((step k).val.height A p - (Word.base Unit).height A p) = _
  rw [height,Word.ground,sub_zero]

def partialJoin : ℕ → Script Unit
  | 0 => ⟨.base Unit,.base Unit⟩
  | k+1 =>
    let x := partialJoin k
    ⟨.add 1 (step k).val x.val,.add 1 (step k).property x.property⟩

abbrev partialAt (k : ℕ) := valAt A p (partialJoin k)

theorem partial_succ (k : ℕ) :
    partialAt A p (k+1) = stage A p k ⊔ partialAt A p k := by
  unfold partialAt valAt
  rw [partialJoin]
  dsimp only
  rw [Word.run,matrix_eq_s]

theorem increasing : Monotone (partialAt A p) :=
  monotone_nat_of_le_succ fun k => by rw [partial_succ]; exact le_sup_right

theorem distance (k : ℕ) :
    edist (partialAt A p k) (partialAt A p (k+1)) ≤ ENNReal.ofReal ((1/2 : ℝ)^(k+1)) := by
  let T := place A p
  have h : unitAt A p ≤ partialAt A p k := increasing A p (Nat.zero_le k)
  rw [edist_eq_rel, T.rel_eq_zero_of_le (increasing A p (Nat.le_succ k)),zero_add,
    partial_succ,T.rel_identity]
  exact (T.rel_bound_trans _ (unitAt A p) _).trans (by rw [T.rel_eq_zero_of_le h,add_zero,cost])

theorem speed (k : ℕ) :
    edist (partialAt A p k) (partialAt A p (k+1)) ≤ (1/2 : ℝ≥0∞) / 2^k := by
  refine (distance A p k).trans ?_
  rw [ENNReal.ofReal_pow (by norm_num),pow_succ, mul_comm, div_eq_mul_inv (1/2 : ℝ≥0∞),
    ENNReal.inv_pow]
  have e : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [e,one_div]

theorem converges : ∃ X, Tendsto (partialAt A p) atTop (𝓝 X) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_geometric_two (1/2) (by simp) (speed A p))

variable {A p} {X : (place A p).Sub Unit}

theorem accuracy (h : Tendsto (partialAt A p) atTop (𝓝 X)) (n : ℕ) :
    edist (partialAt A p n) X ≤ 1 / 2^n := by
  have e := edist_le_of_edist_le_geometric_two_of_tendsto (1/2) (speed A p) h n
  rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at e
  exact e

theorem retained (h : Tendsto (partialAt A p) atTop (𝓝 X)) (n : ℕ) :
    partialAt A p n ≤ X := by
  have e := Both.sup_lim (tendsto_const_nhds (x := partialAt A p n)) h
  have f : Tendsto (partialAt A p) atTop (𝓝 (partialAt A p n ⊔ X)) := by
    refine e.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact sup_eq_right.mpr (increasing A p hk)
  exact sup_eq_right.mp (tendsto_nhds_unique f h)

theorem fixed (h : Tendsto (partialAt A p) atTop (𝓝 X)) (n : ℕ) :
    tube A p n X = X :=
  sup_eq_left.mpr (((place A p).scale_le _ (Nat.cast_nonneg n) _ h_ss_identity_mem).trans
    (retained h 0))

theorem below (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (k : ℕ) :
    partialAt A p k ≤ (place A p).scale (-(k : ℝ)) (unitAt A p) := by
  induction k with
  | zero => rw [Nat.cast_zero,neg_zero,s_identity h_ss_identity_mem]; exact le_rfl
  | succ k ih =>
    rw [partial_succ]
    refine sup_le ?_ (ih.trans (sub_add_cancel_sub_nonneg_le (neg_le_neg
      (by norm_cast; omega)) h_ss_identity_mem))
    apply (monotone_in_proof (k+1 : ℕ) ((step k).val.marked A p)
      ((place A p).scale_mem_C _ _ h_ss_identity_mem)).mp
    rw [shifted_step, ← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,
      add_neg_cancel,s_identity h_ss_identity_mem]
    exact sup_le (A.isPure_and_localRank_eq_rank p _).1.2.1
      ((place A p).scale_le _ (Nat.cast_nonneg _) _ h_ss_identity_mem)

theorem beyond (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (k : ℕ) :
    (place A p).rel (stage A p k) ((place A p).scale (-(k : ℝ)) (unitAt A p)) =
      ENNReal.ofReal (massAt k) := by
  let T := place A p
  have c := T.scale_mem_C (-(k : ℝ)) (unitAt A p) h_ss_identity_mem
  have b := h_s_tendsto_mem (-(k : ℝ)) (T.pow_mem Unit)
  rw [← ENNReal.ofReal_toReal (rel_distinct_s_membership ((step k).val.lat A p) b),
    ← ClosedSubmoduleSystem.rel_eq_enn_real ((k+1 : ℕ) : ℝ) ((step k).val.marked A p) c,
    shifted_step, ← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,
    Nat.cast_succ, add_right_comm, add_neg_cancel, zero_add]
  have f : floorAt A p Unit (k+1) ≤ T.scale 1 (unitAt A p) :=
    sub_add_cancel_sub_nonneg_le (by norm_cast; omega) h_ss_identity_mem
  rw [tube,subInProof,sup_comm,T.rel_identity_trans f]
  exact congrArg ENNReal.ofReal
    ((A.isPure_and_localRank_eq_rank p (ev A (piece k))).2.trans (piece_rank A k))

theorem residual_bounds (h : Tendsto (partialAt A p) atTop (𝓝 X)) (w : ℕ) :
    ENNReal.ofReal (massAt w) ≤ (place A p).rel X ((place A p).scale (-(w : ℝ)) (unitAt A p)) ∧
      (place A p).rel X ((place A p).scale (-(w : ℝ)) (unitAt A p)) ≤ 1 / 2^w := by
  have r := retained h (w+1)
  rw [partial_succ] at r
  have u := accuracy h w
  rw [edist_eq_rel,(place A p).rel_eq_zero_of_le (retained h w),zero_add] at u
  rw [← beyond A p w]
  exact ⟨(place A p).rel_bound_enn_real (le_sup_left.trans r) _,
    ((place A p).rel_bound X (below A p w)).trans u⟩

theorem unbounded (h : Tendsto (partialAt A p) atTop (𝓝 X)) (w : ℝ) :
    ¬ X ≤ (place A p).scale (-w) (unitAt A p) := by
  obtain ⟨k,hk⟩ := exists_nat_gt w
  have r := retained h (k+1)
  rw [partial_succ] at r
  intro b
  exact crosses A p k ((le_sup_left.trans r).trans
    (b.trans (sub_add_cancel_sub_nonneg_le (neg_le_neg hk.le) h_ss_identity_mem)))

theorem no_raw (h : Tendsto (partialAt A p) atTop (𝓝 X)) (n : ℕ) (w : ℝ) :
    ¬ Raw A p ((place A p).scale w (tube A p n X)) := by
  rw [fixed h]
  rintro ⟨j,_,t,S,e⟩
  have z : X ∈ (place A p).C Unit :=
    (place A p).L_le_C _ (Near.lat (A := A) (p := p) ⟨partialJoin,h⟩)
  have b : (place A p).scale w X ≤ unitAt A p := by
    rw [← e]
    exact (A.map_realize_le p t S).trans (A.isPure_and_localRank_eq_rank p _).1.2.1
  apply unbounded h w
  apply (monotone_in_proof w z ((place A p).scale_mem_C _ _ h_ss_identity_mem)).mp
  rw [← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,add_neg_cancel,
    s_identity h_ss_identity_mem]
  exact b

theorem separation (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    ∃ Y : Window A p Unit, Y.val ∈ (place A p).L Unit ∧ unitAt A p ≤ Y.val ∧
      Tendsto (partialAt A p) atTop (𝓝 Y.val) ∧
      (∀ n : ℕ, edist (partialAt A p n) Y.val ≤ 1 / 2^n) ∧
      (∀ w : ℝ, ¬ Y.val ≤ (place A p).scale (-w) (unitAt A p)) ∧
      (∀ (n : ℕ) (w : ℝ), ¬ Raw A p ((place A p).scale w (tube A p n Y.val))) := by
  obtain ⟨X,h⟩ := converges A p
  have a : Near A p X := ⟨partialJoin,h⟩
  have r : ∀ n, Near A p (tube A p n X) := fun n => (fixed h n).symm ▸ a
  exact ⟨⟨X,(place A p).L_le_C _ a.lat,r⟩,a.lat,retained h 0,h,accuracy h,unbounded h,no_raw h⟩

end BeyondFixedMarks.Escape


