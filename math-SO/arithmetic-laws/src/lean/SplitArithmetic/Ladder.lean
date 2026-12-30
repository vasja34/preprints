import SplitArithmetic.Rules
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! For every nonnegative level m, five fixed names and the
m+1 names D, D₁, …, Dₘ. The last one feeds Y as a child. -/
namespace SplitArithmetic.Ladder
abbrev Name (m : ℕ) := Fin 5 ⊕ Fin (m+1)

variable {m : ℕ}

def first (i : Fin 5) : Name m := .inl i
def beam (j : ℕ) (h : j ≤ m) : Name m := .inr ⟨j,Nat.lt_succ_of_le h⟩
def base : Name m := beam 0 (Nat.zero_le _)
def tip (m : ℕ) : Name m := beam m le_rfl

def rule (m : ℕ) : Name m → Name m × Name m
  | .inl i => ![(first 0, first 3), (first 1, first 3), (first 2, first 4),
                (first 0, first 2), (first 1, tip m)] i
  | .inr ⟨0, _⟩ => (base,first 4)
  | .inr ⟨j+1, h⟩ => (base,beam j (by omega))

def value (m : ℕ) : Name m → Plane
  | .inl i => ![(-1,-1),(0,-(m:ℤ)-1),(1,1),(0,0),(0,0)] i
  | .inr i => (0,(i.val : ℤ)+1)

def delay : ℕ → ℤ
  | 0 => 0
  | j+1 => delay j + (j:ℤ) + 2

def price (m : ℕ) : Name m → ℤ
  | .inl i => ![1,-1-delay m,0,1,-1] i
  | .inr i => delay i.val

abbrev child (m : ℕ) := fork (rule m)
abbrev q (m : ℕ) := weights (value m)

theorem down (S : Name m → Prop) (c : ClosedUnder (rule m) S) (j : ℕ) (h : j ≤ m)
    (p : S (beam j h)) : S base ∧ ∀ k (e : k ≤ m), k ≤ j → S (beam k e) := by
  induction j with
  | zero =>
    refine ⟨p, fun k _ le => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact p
  | succ j ih =>
    have prior : S (beam j (by omega)) := (c _ p).2
    obtain ⟨b, a⟩ := ih (by omega) prior
    refine ⟨b, fun k e le => ?_⟩
    by_cases h : k = j+1
    · subst k; exact p
    exact a k e (by omega)

theorem sheet (m : ℕ) : Sheet (child m) := by
  apply closure
  intro S c h
  have A : S (first 0) → S (first 0) ∧ S (first 3) := c _
  have B : S (first 1) → S (first 1) ∧ S (first 3) := c _
  have C : S (first 2) → S (first 2) ∧ S (first 4) := c _
  have D : S base → S base ∧ S (first 4) := c _
  have X : S (first 3) → S (first 0) ∧ S (first 2) := c _
  have Y : S (first 4) → S (first 1) ∧ S (tip m) := c _
  have y : S (first 4) := by
    obtain ⟨i, hi⟩ := h
    rcases i with i | ⟨j,hj⟩
    · fin_cases i
      · exact (C (X (A hi).2).2).2
      · exact (C (X (B hi).2).2).2
      · exact (C hi).2
      · exact (C (X hi).2).2
      · exact hi
    exact (D (down S c j (by omega) hi).1).2
  have x := (B (Y y).1).2
  rintro (i | ⟨j,hj⟩)
  · fin_cases i
    · exact (X x).1
    · exact (Y y).1
    · exact (X x).2
    · exact x
    · exact y
  exact (down S c m le_rfl (Y y).2).2 j (by omega) (by omega)

theorem rules_hold (m : ℕ) (i : Name m) :
    value m i = value m (rule m i).1 + value m (rule m i).2 := by
  rcases i with i | ⟨j,hj⟩
  · fin_cases i <;> ext <;> simp [rule, first, value, tip, beam]
  cases j <;> ext <;> simp [rule, first, base, beam, value]
  ring

theorem row_test (m : ℕ) :
    boundsImage (child m) (q m) m (weights (price m)) := by
  apply potential
  rintro (i | ⟨j,hj⟩)
  · fin_cases i <;> simp [rule, first, value, price, tip, beam]
  cases j <;> simp [rule, first, base, beam, value, price, delay]
  ring_nf
  simp

end SplitArithmetic.Ladder
