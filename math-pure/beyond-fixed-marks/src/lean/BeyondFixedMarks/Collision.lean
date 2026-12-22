module

public import BeyondFixedMarks.Adjusted

@[expose] public section

/-! Two integral words separate the raw difference thresholds from adjusted recovery. -/

noncomputable section
namespace BeyondFixedMarks.Collision
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open BeyondFixedMarks.Local IntegralRealization Matrix

open ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

def outer (w : ℕ) : Script Unit :=
  ⟨.move ((-((w+1 : ℕ) : ℤ)) : ℤ) (.base Unit),
    .move ((-((w+1 : ℕ) : ℤ)) : ℤ) (.base Unit)⟩

def splitHalf (w : ℕ) : Script Unit :=
  ⟨.move ((-((w+2 : ℕ) : ℤ)) : ℤ) (.seed 2 (gauge 0)),
    .move ((-((w+2 : ℕ) : ℤ)) : ℤ) (.seed 2 (gauge 0))⟩

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (w : ℕ)

abbrev X := valAt A p (outer w)
abbrev Y := valAt A p (splitHalf w)
abbrev base := ceilingAt A p Unit w
abbrev unit := Escape.unitAt A p
abbrev half := A.realize p (ev A (gauge 0))

theorem outer_eq : X A p w = ceilingAt A p Unit (w+1) := by
  unfold X valAt outer
  dsimp only
  rw [Word.run,Rat.cast_intCast,Int.cast_neg,Int.cast_natCast,Word.run]
  rfl

theorem shifted_y :
    (place A p).scale (w+2 : ℕ) (Y A p w) = tube A p 2 (half A p) := by
  unfold Y valAt splitHalf
  dsimp only
  rw [Word.run,Rat.cast_intCast,Int.cast_neg,Int.cast_natCast,
    ← ClosedSubmoduleSystem.single_eq_mul _ _ ((Word.seed 2 (gauge 0)).marked A p),
    add_neg_cancel,s_identity ((Word.seed 2 (gauge 0)).marked A p)]
  rfl

theorem shifted_x :
    (place A p).scale (w+2 : ℕ) (X A p w) = (place A p).scale 1 (unit A p) := by
  rw [outer_eq,ceilingAt,← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem]
  congr 1
  push_cast
  ring

theorem lower_x : base A p w ≤ X A p w := by
  rw [outer_eq]
  exact sub_add_cancel_sub_nonneg_le (neg_le_neg (by norm_cast; omega)) h_ss_identity_mem

theorem lower_y : base A p w ≤ Y A p w := by
  apply (monotone_in_proof (w+2 : ℕ) ((place A p).scale_mem_C _ _ h_ss_identity_mem)
    ((splitHalf w).val.marked A p)).mp
  rw [shifted_y, ← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem]
  have e : ((w+2 : ℕ) : ℝ) + -(w : ℝ) = (2 : ℕ) := by push_cast; ring
  rw [e]
  exact le_sup_right

theorem same_height : (outer w).val.height A p = (splitHalf w).val.height A p := by
  unfold outer splitHalf
  dsimp only
  rw [Word.offset,Word.offset,Word.ground,Word.closed_form,MinimalSystems.half,
    Fintype.card_unit]
  push_cast
  ring

theorem yx : (place A p).rel (Y A p w) (X A p w) = 1/2 := by
  let T := place A p
  have d := (A.isPure_and_localRank_eq_rank p (ev A (gauge 0))).2
  change (T.rel (half A p) (T.scale 1 (unit A p))).toReal = num A (gauge 0) at d
  rw [MinimalSystems.half] at d
  have g := rel_distinct_s_membership ((splitHalf w).val.lat A p) ((outer w).val.lat A p)
  have e : (T.rel (Y A p w) (X A p w)).toReal = 1/2 := by
    rw [← ClosedSubmoduleSystem.rel_eq_enn_real ((w+2 : ℕ) : ℝ)
      ((splitHalf w).val.marked A p) ((outer w).val.marked A p),shifted_y,shifted_x]
    have b : floorAt A p Unit 2 ≤ T.scale 1 (unit A p) :=
      sub_add_cancel_sub_nonneg_le (by norm_num) h_ss_identity_mem
    rw [tube,subInProof,sup_comm,T.rel_identity_trans b]
    exact d
  rw [← ENNReal.ofReal_toReal g,e,ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem xy : (place A p).rel (X A p w) (Y A p w) = 1/2 := by
  rw [← yx A p w]
  have x := (outer w).val.lat A p
  have y := (splitHalf w).val.lat A p
  apply (ENNReal.toReal_eq_toReal_iff' (rel_distinct_s_membership x y)
    (rel_distinct_s_membership y x)).mp
  rw [rel_identity_unit_translation x y,rel_identity_unit_translation y x,sup_comm]
  exact congrArg (_ - ·) (same_height A p w).symm

theorem same {Z : (place A p).Sub Unit} (b : Z ≤ base A p w) :
    (place A p).rel (X A p w) Z = (place A p).rel (Y A p w) Z := by
  let T := place A p
  rw [T.rel_add b (lower_x A p w), T.rel_add b (lower_y A p w)]
  congr 1
  have x := (outer w).val.lat A p
  have y := (splitHalf w).val.lat A p
  have v : base A p w ∈ (place A p).L Unit := h_s_tendsto_mem _ ((place A p).pow_mem Unit)
  apply (ENNReal.toReal_eq_toReal_iff' (rel_distinct_s_membership x v)
    (rel_distinct_s_membership y v)).mp
  rw [rel_identity_unit_translation x v,rel_identity_unit_translation y v,
    sup_eq_left.mpr (lower_x A p w),sup_eq_left.mpr (lower_y A p w)]
  exact congrArg (· - _) (same_height A p w)

theorem dominated {Z : (place A p).Sub Unit} (b : Z ≤ X A p w) :
    (place A p).rel (X A p w) Z ≤ (place A p).rel (Y A p w) Z := by
  let T := place A p
  have h := T.rel_bound_trans (X A p w ⊔ Y A p w) (Y A p w) Z
  rw [T.rel_add b le_sup_left,T.rel_identity,sup_comm,T.rel_identity,yx,xy] at h
  exact ENNReal.le_of_add_le_add_left (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) h

def dense (p : Nat.Primes) : Presentation Unit :=
  Presentation.shifted p 0 (RankComparison.full Unit)

def sparse (p : Nat.Primes) : Presentation Unit :=
  raised p 2 (Presentation.shifted p 0 (gauge 0))

theorem first :
    destination A p 0 (w+1) (dense p) = X A p w := by
  rw [outer_eq,ceilingAt,destination,Local.test,dense,Presentation.unit,
    Nat.cast_zero,s_identity h_ss_identity_mem]
  have f : floorAt A p Unit (0+(w+1)) ≤ (place A p).o.pow Unit :=
    (place A p).scale_le _ (Nat.cast_nonneg _) _ h_ss_identity_mem
  exact congrArg _ (sup_eq_left.mpr f)

theorem second :
    destination A p 0 (w+2) (sparse p) = Y A p w := by
  have d := shifted_y A p w
  rw [destination,Local.test,sparse,raised_eq,Local.test,Presentation.value_shifted,
    Nat.cast_zero,s_identity (A.isPure_and_localRank_eq_rank _ _).1.1]
  have f : floorAt A p Unit (0+(w+2)) ≤ tube A p 2 (half A p) :=
    le_sup_of_le_right (sub_add_cancel_sub_nonneg_le (by norm_cast; omega) h_ss_identity_mem)
  change (place A p).scale (-((w+2 : ℕ) : ℝ)) (tube A p 2 (half A p) ⊔ floorAt A p Unit (0+(w+2))) = _
  rw [sup_eq_left.mpr f,← d,
    ← ClosedSubmoduleSystem.single_eq_mul _ _ ((splitHalf w).val.marked A p),
    neg_add_cancel,s_identity ((splitHalf w).val.marked A p)]

theorem frozen (n v : ℕ) (h : v ≤ w) (U : Presentation Unit) :
    (place A p).rel (X A p w) (destination A p n v U) =
      (place A p).rel (Y A p w) (destination A p n v U) := by
  apply same
  exact (range_at A p n v U).2.trans
    (sub_add_cancel_sub_nonneg_le (neg_le_neg (by exact_mod_cast h)) h_ss_identity_mem)

theorem flat (n v : ℕ) (h : v ≤ w+1) (U : Presentation Unit) :
    excess A p (X A p w) (Y A p w) n v U = 0 := by
  apply tsub_eq_zero_of_le
  apply dominated
  rw [outer_eq]
  exact (range_at A p n v U).2.trans
    (sub_add_cancel_sub_nonneg_le (neg_le_neg (by exact_mod_cast h)) h_ss_identity_mem)

theorem sharp :
    excess A p (Y A p w) (X A p w) 0 (w+1) (dense p) = 1/2 ∧
    excess A p (X A p w) (Y A p w) 0 (w+2) (sparse p) = 1/2 := by
  simp only [excess,first,second,xy,yx,
    (place A p).rel_eq_zero_of_le (le_refl _),tsub_zero,and_self]

theorem same_inputs (n v : ℕ) (h : v ≤ w) :
    costs A p n v (X A p w) = costs A p n v (Y A p w) ∧
    (place A p).rel (X A p w) (X A p w) ≠ (place A p).rel (X A p w) (Y A p w) := by
  refine ⟨funext (frozen A p w n v h),?_⟩
  rw [xy,(place A p).rel_eq_zero_of_le le_rfl,one_div]
  exact Ne.symm (ENNReal.inv_ne_zero.mpr (by norm_num))

theorem recovered (n : ℕ) :
    adjusted p (costs A p n (w+1) (X A p w)) (costs A p n (w+1) (Y A p w)) = 1/2 ∧
    adjusted p (costs A p n (w+1) (Y A p w)) (costs A p n (w+1) (X A p w)) = 1/2 := by
  have f : floorAt A p Unit n ≤ base A p w :=
    sub_add_cancel_sub_nonneg_le ((neg_nonpos.mpr (Nat.cast_nonneg w)).trans (Nat.cast_nonneg n))
      h_ss_identity_mem
  have a : tube A p n (X A p w) = X A p w := sup_eq_left.mpr (f.trans (lower_x A p w))
  have b : tube A p n (Y A p w) = Y A p w := sup_eq_left.mpr (f.trans (lower_y A p w))
  have x : Near A p (tube A p n (X A p w)) := by
    rw [a]; exact ⟨fun _ => outer w,tendsto_const_nhds⟩
  have y : Near A p (tube A p n (Y A p w)) := by
    rw [b]; exact ⟨fun _ => splitHalf w,tendsto_const_nhds⟩
  have d := read_both n (w+1) x y (Or.inl (a.trans (outer_eq A p w)).le)
  rw [a,b,xy,yx] at d
  exact d

end BeyondFixedMarks.Collision

