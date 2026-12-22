module

public import UnaryHeights.Finite.Budget

@[expose] public section

/-! A query with a nontrivial integral matrix, evaluated on actual geometries. -/

noncomputable section
namespace HeightTest.Scalar
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (a : ℤ) (b : ℚ)

abbrev t (a : ℤ) := a • (1 : Matrix Unit Unit ℤ)
def source : Unary := .base Unit
def target : Unary := .move b source
def joined : Unary := .add (t a) source (target b)
def fibre : Unary := .cut (t a) source (target b)

theorem pair_sum : (joined a b).height A p + (fibre a b).height A p = -(b : ℝ) := by
  rw [joined, fibre, Word.conservation, target, source, Word.offset, Word.ground,
    Fintype.card_unit, Nat.cast_one, mul_one, zero_sub, zero_add]

theorem joined_value (ha : a ≠ 0) : (joined a b).height A p =
    -min (padicValInt p.val a : ℝ) (b : ℝ) := by
  let T := place A p
  let U := T.o.pow Unit
  have image : U.map (t a) = T.scale (padicValInt p.val a) U :=
    A.map_smul_eq_scale_padicValInt p _ h_ss_identity_mem a ha
  have j : (joined a b).run A p = T.scale (min (padicValInt p.val a : ℝ) (b : ℝ)) U := by
    change U.map (t a) ⊔ T.scale b U = _
    rw [image]
    rcases le_total (padicValInt p.val a : ℝ) (b : ℝ) with h|h
    · rw [min_eq_left h, sup_eq_left.mpr (sub_add_cancel_sub_nonneg_le h h_ss_identity_mem)]
    · rw [min_eq_right h, sup_eq_right.mpr (sub_add_cancel_sub_nonneg_le h h_ss_identity_mem)]
  have z : T.toLatticeSystem.logIndex U = 0 := sub_self _
  rw [Word.height, j, integral_identity_identity_range_gt_rel _ (T.pow_mem Unit), z,
    Fintype.card_unit, Nat.cast_one, mul_one, zero_sub]

theorem fibre_value (ha : a ≠ 0) : (fibre a b).height A p =
    -(b : ℝ) + min (padicValInt p.val a : ℝ) (b : ℝ) := by
  linarith [pair_sum A p a b, joined_value A p a b ha]

def pairList (a : ℤ) (b : ℚ) := [joined a b, fibre a b]

theorem pair_budget (B : ArithmeticGaussianGeometry) {k : ℕ} (hk : 0 < k)
    (g : GridTransfer A B p (pairList a b) (radius (pairList a b)) k) :
    |(joined a b).height A p - (joined a b).height B p| ≤ 1 / (k : ℝ) := by
  have m (C : ArithmeticGaussianGeometry) :
      heightSum C p ([joined a b] ++ [fibre a b]) = -(b : ℝ) := by
    simp only [List.singleton_append, total_cons, total_nil, add_zero, pair_sum]
  have u := two_sides (x := joined a b) (F := [joined a b]) (G := [fibre a b])
    (fun C => by simp) ((m A).trans (m B).symm) hk g
  simpa only [abs_le, List.length_singleton, Nat.cast_one, neg_div] using u

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩
abbrev three : Nat.Primes := ⟨3, Nat.prime_three⟩

theorem two_three :
    (joined 2 1).height A two = -1 ∧ (fibre 2 1).height A two = 0 ∧
    (joined 2 1).height A three = 0 ∧ (fibre 2 1).height A three = -1 := by
  have x : padicValInt two.val 2 = 1 := padicValInt.self (p := 2) (by decide)
  have y : padicValInt three.val 2 = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  norm_num [joined_value _ _ _ _ (by decide : (2 : ℤ) ≠ 0),
    fibre_value _ _ _ _ (by decide : (2 : ℤ) ≠ 0), x, y]

theorem replies :
    (question 2 (joined 2 1) (-1)).height A two < 0 ∧
    0 < (question 2 (fibre 2 1) (-1)).height A two ∧
    0 < (question 2 (joined 2 1) (-1)).height A three ∧
    (question 2 (fibre 2 1) (-1)).height A three < 0 ∧
    (question 2 (joined 2 1) (-2)).height A two = 0 ∧
    (Grid.schedule (pairList 2 1) (radius (pairList 2 1)) 2).length = 10 := by
  obtain ⟨a,b,c,d⟩ := two_three A
  have size : radius (pairList 2 1) = 1 := by
    norm_num [pairList, radius, joined, fibre, target, source, Word.width]
  norm_num [question, Word.offset, a, b, c, d, size]
  change (Grid.schedule ([joined 2 1] ++ [fibre 2 1]) 1 2).length = _
  rw [Grid.cost]
  decide

end HeightTest.Scalar
