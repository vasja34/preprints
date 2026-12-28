module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace CommonFactors

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- Directed loss on imposing a test. -/
def loss (A B : L) : ℝ := val A - val (A ⊓ B)

theorem nonnegative (A B : L) : 0 ≤ loss A B :=
  sub_nonneg.mpr (strict.monotone inf_le_left)

theorem smaller (A B X : L) (h : A ≤ B) : loss A X ≤ loss B X := by
  have j := strict.monotone (sup_le_sup_right h X)
  unfold loss
  linarith [val_sup_add_val_inf B X, val_sup_add_val_inf A X]

theorem test_cost (A B X : L) (h : A ≤ B) :
    val (B ⊓ X) - val (A ⊓ X) ≤ val B - val A := by
  have k := smaller A B X h
  unfold loss at k
  linarith

theorem triangle (A B C : L) : loss A C ≤ loss A B + loss B C := by
  have h := smaller (A ⊓ B) B C inf_le_right
  have j : A ⊓ B ⊓ C ≤ A ⊓ C := inf_le_inf_right _ inf_le_left
  unfold loss at *
  linarith [strict.monotone j]

theorem subadditive (A B C : L) : loss A (B ⊓ C) ≤ loss A B + loss A C := by
  have h := smaller (A ⊓ B) A C inf_le_left
  unfold loss at *
  rw [← inf_assoc]
  linarith

/-- The ranks of two kernel tests determine the output, after rank-nullity. -/
theorem transfer (A B T : L) (rB rBT out : ℝ)
    (first : rB = loss A B) (joint : rBT = loss A (B ⊓ T))
    (last : out = loss (A ⊓ B) T) : out = rBT - rB := by
  unfold loss at *
  rw [← inf_assoc] at joint
  linarith

theorem midpoint_exact (a b c : ℝ) (ha : a ≤ c / 4) (hb : b ≤ c / 4)
    (steps : c ≤ 2*a+2*b) : a = c / 4 ∧ b = c / 4 := by
  constructor <;> linarith

/-- Equality of the two selected cuts is exactly the diagonal equality. -/
theorem same_cut (A B : L) (h : val A = val B) : val (A ⊓ B) = val A ↔ A = B := by
  constructor
  · intro eq
    have left : A ⊓ B = A := by
      by_contra hn
      have s := strict (lt_of_le_of_ne inf_le_left hn)
      linarith
    have right : A ⊓ B = B := by
      by_contra hn
      have s := strict (lt_of_le_of_ne inf_le_right hn)
      linarith
    exact left.symm.trans right
  · intro eq
    rw [eq, inf_idem]

theorem upper_cap (W X Y : L) (p u v : ℝ)
    (x : val (W ⊓ X) = p*u) (y : val (W ⊓ Y) = p*v)
    (xy : val (X ⊓ Y) = u*v) :
    val (W ⊓ X ⊓ Y) ≤ min (p*u) (min (p*v) (u*v)) := by
  rw [← x, ← y, ← xy]
  exact le_min (strict.monotone inf_le_left) (le_min
    (strict.monotone (inf_le_inf_right _ inf_le_left))
    (strict.monotone (inf_le_inf_right _ inf_le_right)))

/-- A list, rather than a set, keeps the price of repeated constraints. -/
def impose (A : L) : List L → L
  | [] => A
  | X :: xs => impose (A ⊓ X) xs

theorem included (A : L) (xs : List L) : impose A xs ≤ A := by
  induction xs generalizing A with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih (A ⊓ x)).trans inf_le_left

theorem membership (A X : L) (xs : List L) (hx : X ∈ xs) : impose A xs ≤ X := by
  induction xs generalizing A with
  | nil => simp at hx
  | cons h t ih =>
    rcases List.mem_cons.mp hx with h'|ht
    · subst X
      exact (included (A ⊓ h) t).trans inf_le_right
    · exact ih (A ⊓ h) ht

theorem charge (A : L) (xs : List L) (c : ℝ)
    (hc : ∀ x ∈ xs, loss A x ≤ c) :
    val A - val (impose A xs) ≤ (xs.length : ℝ)*c := by
  induction xs generalizing A with
  | nil => simp [impose]
  | cons h t ih =>
    have hh := hc h List.mem_cons_self
    have ht := ih (A ⊓ h) (fun x hx =>
      (smaller _ A x inf_le_left).trans (hc x (List.mem_cons_of_mem _ hx)))
    simp only [impose, List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold loss at hh
    linarith

end CommonFactors
