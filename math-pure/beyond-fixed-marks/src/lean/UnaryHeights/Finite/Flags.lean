module

public import UnaryHeights.Observations.Words
public import UnaryHeights.Finite.Coordinate
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ExistsIsLUB

@[expose] public section

/-! Exact unrolling of finite-coordinate observations before any geometry is given. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.ClosedSubmoduleSystem MarkedSystem.LocalCore

abbrev Unary := Word Unit

def heightSum (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (L : List Unary) : ℝ :=
  (L.map (Word.height A p)).sum

@[simp] theorem total_nil (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    heightSum A p [] = 0 := by simp [heightSum]

@[simp] theorem total_cons (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (u : Unary) (L : List Unary) : heightSum A p (u :: L) = u.height A p + heightSum A p L := by
  simp [heightSum]

@[simp] theorem total_append (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (L R : List Unary) : heightSum A p (L ++ R) = heightSum A p L + heightSum A p R := by
  simp [heightSum]

variable {i : Type} [Fintype i]

namespace Word

/-- Rational radius computed from the syntax. No bound on a Gaussian label is required. -/
def width : {j : Type} → [Fintype j] → Word j → ℚ
  | _, _, @Word.base _ _ => 0
  | _, _, @Word.seed _ _ n _ => n
  | _, _, @Word.move _ fj q x => letI := fj; width x + |q|
  | _, _, @Word.add _ _ f g _ x y => letI := f; letI := g; max (width x) (width y)
  | _, _, @Word.cut _ _ f g _ x y => letI := f; letI := g; max (width x) (width y)

theorem width_nonneg (x : Word i) : 0 ≤ x.width := by
  induction x with
  | base => exact le_rfl
  | seed => exact Nat.cast_nonneg _
  | move _ _ h => exact add_nonneg h (abs_nonneg _)
  | add _ _ _ h _ | cut _ _ _ h _ => exact le_trans h (le_max_left _ _)

theorem strip (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Word i) :
    Strip (place A p) x.width (x.run A p) := by
  induction x with
  | base j => simpa only [width, Rat.cast_zero, run] using Strip.unit (place A p) j
  | seed n e =>
    rw [width, Rat.cast_natCast]
    exact Strip.seed (A.isPure_and_localRank_eq_rank p _).1 n
  | move q x h =>
    rw [width, Rat.cast_add, Rat.cast_abs]
    exact h.move (x.marked A p) q
  | add t _ _ h g =>
    rw [width, Rat.cast_max]
    exact h.add g t
  | cut t _ _ h g =>
    rw [width, Rat.cast_max]
    exact h.cut g t

theorem bound (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (u : Unary) :
    |u.height A p| ≤ (u.width : ℝ) := by
  let T := place A p
  have b := u.strip A p
  have h := T.pow_mem Unit
  have z : T.toLatticeSystem.logIndex (T.o.pow Unit) = 0 := sub_self _
  have l := SubalgebraIsFractionRingCondition.integral_identity_bound (u.lat A p)
    (h_s_tendsto_mem (u.width : ℝ) h) b.1
  have r := SubalgebraIsFractionRingCondition.integral_identity_bound
    (h_s_tendsto_mem (-(u.width : ℝ)) h) (u.lat A p) b.2
  rw [integral_identity_identity_range_gt_rel _ h, z] at l r
  apply abs_le.mpr
  simpa only [height, T, Fintype.card_unit, Nat.cast_one, mul_one, zero_sub, neg_neg] using And.intro l r

variable {n : ℕ} [DecidableEq i]

def lastWord (c : Coordinate i (Fin n)) (x : Word i) : Unary :=
  add c.projectLast x (move x.width (base Unit))

def restWord (c : Coordinate i (Fin n)) (x : Word i) : Word (Fin n) :=
  cut c.includeRest (move (-x.width) (base (Fin n))) x

theorem last_exact (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (c : Coordinate i (Fin n)) (x : Word i) :
    (lastWord c x).run A p = (x.run A p).map c.projectLast :=
  (x.strip A p).project _ _ c.last

theorem rest_exact (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (c : Coordinate i (Fin n)) (x : Word i) :
    (restWord c x).run A p = (x.run A p).comap c.includeRest := by
  simp only [restWord, run, Rat.cast_neg]
  exact (x.strip A p).pull _ _ c.rest

theorem split_exact (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
    (c : Coordinate i (Fin n)) (x : Word i) :
    (lastWord c x).height A p + (restWord c x).height A p = x.height A p := by
  unfold height
  rw [last_exact, rest_exact, add_comm]
  exact ((place A p).integral_identity_eq_deg _ _ _ _ c.rest c.last
    c.decomposition c.orthogonal (x.lat A p)).symm

end Word

/-- Report the last coordinate first and recurse in the zero fibre, in the supplied order. -/
def peel : (d : ℕ) → {j : Type} → [Fintype j] → [DecidableEq j] →
    (j ≃ Fin d) → Word j → List Unary
  | 0, _, _, _, _, _ => []
  | d+1, _, _, _, e, x =>
    let c := lastSplit e
    Word.lastWord c x :: peel d (Equiv.refl (Fin d)) (Word.restWord c x)

theorem peel_count (d : ℕ) [DecidableEq i] (e : i ≃ Fin d) (x : Word i) :
    (peel d e x).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => rw [peel, List.length_cons, ih]

theorem peel_total (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (d : ℕ)
    [DecidableEq i] (e : i ≃ Fin d) (x : Word i) :
    heightSum A p (peel d e x) = x.height A p := by
  induction d generalizing i with
  | zero =>
    let _ : IsEmpty i := Function.isEmpty e
    have z : x.run A p = (place A p).o.pow i := by
      apply Sub.ext
      intro y
      rw [Subsingleton.elim y 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    rw [peel, total_nil, Word.height, z]
    exact (sub_self _).symm
  | succ d ih => rw [peel, total_cons, ih, Word.split_exact]

/-- A fixed order suffices for auxiliary expressions with no chosen order. -/
def flag (x : Word i) : List Unary := by
  classical
  exact peel (Fintype.card i) (Fintype.equivFin i) x

theorem flag_total (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Word i) :
    heightSum A p (flag x) = x.height A p := by
  classical
  exact peel_total A p _ _ _

theorem flag_count (x : Word i) : (flag x).length = Fintype.card i := by
  classical
  exact peel_count _ _ _

end HeightTest
