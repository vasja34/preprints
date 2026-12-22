module

public import UnaryHeights.Observations.Words

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def Rises (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) := ∀ {i : Type} [Fintype i] (x : Word i),
  x.height A p ≤ x.height B p
def Equal (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) := ∀ {i : Type} [Fintype i] (x : Word i),
  x.height A p = x.height B p

theorem profiles (h : Rises A B p) : Profiles A B := by
  apply squeeze_profile
  intro j _ e
  have w := h (.seed 1 e)
  simpa only [Word.closed_form,Nat.cast_one,one_mul,sub_le_sub_iff_right] using w

theorem paired (h : Rises A B p) (t : Matrix k i ℤ) (x : Word i) (y : Word k)
    (s : x.height A p = x.height B p) (r : y.height A p = y.height B p) :
    (Word.add t x y).height A p = (Word.add t x y).height B p ∧
    (Word.cut t x y).height A p = (Word.cut t x y).height B p := by
  have a := Word.conservation A p t x y
  rw [s,r,← Word.conservation B p t x y] at a
  have u := h (.add t x y)
  have v := h (.cut t x y)
  constructor <;> linarith

theorem symmetric (h : Rises A B p) : Equal A B p := by
  intro j _ e
  induction e with
  | base j => rw [Word.ground,Word.ground]
  | seed n e => rw [Word.closed_form,Word.closed_form,profiles h e]
  | move r _ g => rw [Word.offset,Word.offset,g]
  | add t x y g l => exact (paired h t x y g l).1
  | cut t x y g l => exact (paired h t x y g l).2

namespace Equal
theorem flip (h : Equal A B p) : Equal B A p := fun x => (h x).symm

theorem rel (h : Equal A B p) (x y : Word i) :
    (place A p).rel (x.run A p) (y.run A p) = (place B p).rel (x.run B p) (y.run B p) := by
  classical
  apply (ENNReal.toReal_eq_toReal_iff' (rel_distinct_s_membership (x.lat A p) (y.lat A p))
    (rel_distinct_s_membership (x.lat B p) (y.lat B p))).mp
  rw [rel_identity_unit_translation (x.lat A p) (y.lat A p),rel_identity_unit_translation (x.lat B p) (y.lat B p)]
  have u := h (.add 1 x y)
  change (place A p).toLatticeSystem.logIndex ((x.run A p).map 1 ⊔ y.run A p) =
    (place B p).toLatticeSystem.logIndex ((x.run B p).map 1 ⊔ y.run B p) at u
  rw [matrix_eq_s,matrix_eq_s] at u
  exact congrArg₂ (· - ·) u (h y)

end Equal

def Accept (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (x : Word i) (q : ℚ) := (q : ℝ) < x.height A p
def Pass (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) := ∀ {i : Type} [Fintype i] (x : Word i) (q : ℚ),
  Accept A p x q → Accept B p x q

theorem cuts : Pass A B p ↔ Equal A B p := by
  constructor
  · intro h
    apply symmetric
    intro j _ x
    by_contra! l
    obtain ⟨q,r,v⟩ := exists_rat_btwn l
    exact (not_lt_of_ge r.le) (h x q v)
  · intro h _ _ x q w
    exact lt_of_lt_of_eq w (h x)

theorem witness (h : ¬ Equal A B p) :
    ∃ (j : Type) (_ : Fintype j) (x : Word j) (q : ℚ),
      x.height B p < q ∧ (q : ℝ) < x.height A p := by
  have g : ¬ Rises A B p := h ∘ symmetric
  unfold Rises at g
  push Not at g
  obtain ⟨j,u,x,l⟩ := g
  exact ⟨j,u,x,exists_rat_btwn l⟩

end HeightTest
