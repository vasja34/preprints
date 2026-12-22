module

public import UnaryHeights.Finite.Budget

@[expose] public section

/-! A containment estimate using exactly the questions of the sum. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.ClosedSubmoduleSystem MarkedSystem.LocalCore
open scoped ENNReal

variable {i j : Type} [Fintype i] [Fintype j]
    {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {k : ℕ}
    (t : Matrix j i ℤ) (x : Word i) (y : Word j)

def insertion (C : ArithmeticGaussianGeometry) (l : Nat.Primes) :=
  (place C l).rel ((x.run C l).map t) (y.run C l)

theorem measured (C : ArithmeticGaussianGeometry) (l : Nat.Primes) :
    insertion t x y C l ≠ ∞ ∧
    (insertion t x y C l).toReal =
        (Word.add t x y).height C l - y.height C l ∧
    (insertion t x y C l).toReal =
        x.height C l - (Word.cut t x y).height C l := by
  have e : insertion t x y C l = (place C l).rel ((Word.add t x y).run C l) (y.run C l) :=
    ((place C l).rel_identity _ _).symm
  have s : (Word.add t x y).run C l ⊔ y.run C l = (Word.add t x y).run C l :=
    sup_eq_left.mpr le_sup_right
  have h := rel_identity_unit_translation ((Word.add t x y).lat C l) (y.lat C l)
  rw [s] at h
  rw [e]
  exact ⟨rel_distinct_s_membership ((Word.add t x y).lat C l) (y.lat C l), h,
    h.trans (by unfold Word.height; have r := Word.conservation C l t x y
                unfold Word.height at r
                linarith)⟩

theorem grouped (hk : 0 < k)
    (g : GridTransfer A B p (batch (.add t x y)) (radius (batch (.add t x y))) k) :
    -((Fintype.card i : ℝ) + (partners x).length) / k ≤
      (insertion t x y A p).toReal - (insertion t x y B p).toReal ∧
    (insertion t x y A p).toReal - (insertion t x y B p).toReal ≤
      ((Fintype.card j : ℝ) + (partners y).length) / k := by
  have f := transfer_sum hk g (flag (.add t x y)) (List.subset_append_left _ _)
  have d := transfer_sum hk g (flag (.cut t x y)) (by
    intro u h
    simp only [batch, partners, List.mem_append]
    exact .inr (.inl (.inl h)))
  have u := transfer_sum hk g (partners x) (by
    intro a h
    simp only [batch, partners, List.mem_append]
    exact .inr (.inl (.inr h)))
  have v := transfer_sum hk g (partners y) (by
    intro a h
    simp only [batch, partners, List.mem_append]
    exact .inr (.inr h))
  rw [flag_total, flag_total, flag_count] at f d
  obtain ⟨_,e,c⟩ := measured t x y A p
  obtain ⟨_,b,r⟩ := measured t x y B p
  constructor
  · rw [neg_div, add_div, c, r]
    linarith only [constant_total A B p x, d, u]
  · rw [add_div, e, b]
    linarith only [constant_total A B p y, f, v]

theorem containment (hk : 0 < k)
    (g : GridTransfer A B p (batch (.add t x y)) (radius (batch (.add t x y))) k)
    (h : (x.run A p).map t ≤ y.run A p) :
    (insertion t x y B p).toReal ≤ ((Fintype.card i : ℝ) + (partners x).length) / k := by
  have z : insertion t x y A p = 0 := (place A p).rel_eq_zero_of_le h
  have a := (grouped t x y hk g).1
  rwa [z, ENNReal.toReal_zero, zero_sub, neg_div, neg_le_neg_iff] at a

end HeightTest
