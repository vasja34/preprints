module

public import UnaryHeights.Observations.Frame

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

def Positive (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∀ {j : Type} [Fintype j] (x : Word j), 0 < x.height A p → 0 < x.height B p

theorem Word.empty [IsEmpty i] (x : Word i) (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    x.height A p = 0 := by
  have h : x.run A p = (place A p).o.pow i := by
    apply Sub.ext
    intro f
    rw [Subsingleton.elim f 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  unfold height
  rw [h]
  exact sub_self _

theorem Word.test [Nonempty i] (x : Word i) (q : ℚ) (A : ArithmeticGaussianGeometry) (p : Nat.Primes) :
    (move (q / Fintype.card i) x).height A p = x.height A p - q := by
  rw [offset,Rat.cast_div,Rat.cast_natCast,div_mul_cancel₀]
  exact_mod_cast (ne_of_gt (Fintype.card_pos (α:=i)))

def Separates (A B : ArithmeticGaussianGeometry) (p : Nat.Primes) : Prop :=
  ∃ (j : Type) (_ : Fintype j) (x : Word j), x.height B p < 0 ∧ 0 < x.height A p

theorem separator : Separates A B p ↔ ¬ Equal A B p := by
  constructor
  · rintro ⟨_,_,x,l,h⟩ e
    exact (lt_irrefl (0:ℝ)) (h.trans ((e x).trans_lt l))
  · intro g
    obtain ⟨j,a,x,q,l,h⟩ := witness g
    cases isEmpty_or_nonempty j with
    | inl u =>
      rw [Word.empty] at h l
      exact (lt_irrefl _ (l.trans h)).elim
    | inr u =>
      exact ⟨j,a,.move (q / Fintype.card j) x,by
        rw [Word.test,Word.test]
        exact ⟨sub_neg.mpr l,sub_pos.mpr h⟩⟩

theorem signs : Positive A B p ↔ Equal A B p := by
  constructor
  · intro h
    by_contra e
    obtain ⟨_,_,x,l,t⟩ := separator.mpr e
    exact (not_lt_of_ge l.le) (h x t)
  · intro e _ _ x
    rw [e x]
    exact id

theorem opposite (h : ¬ Equal A B p) : Separates A B p ∧ Separates B A p :=
  ⟨separator.mpr h,separator.mpr (fun f => h (Equal.flip f))⟩

end HeightTest
