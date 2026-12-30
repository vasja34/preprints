import Splitting.Consequence
import Splitting.Barrier
import Splitting.Coordinates

namespace Splitting.Logic
open Splitting Splitting.Term Splitting.Identities

variable {d e : Term} {k : Nat}

theorem fits_weight (d e : Term) : Fits d e ↔ weight d ∣ weight e := by
  constructor
  · rintro ⟨t, ok⟩
    exact ⟨weight t, ((weight_iff _ _).mp ok.symm).trans (translate_action d t)⟩
  · rintro ⟨b, tag⟩
    refine ⟨showForm (readInt b), (weight_iff _ _).mpr ?_⟩
    rw [translate_action, weight_onto, tag]

theorem live_weight (d : Term) : (¬ d ≃ₛ c) ↔ weight d ≠ 0 :=
  not_congr (weight_iff d c)

abbrev BinaryExpr := SheetExpr (Fin 2)

/-- Every coefficient is expanded into joins and bars applied to p.
    The expression itself never contains an object parameter. -/
def copiesExpr (m : Int) (p : BinaryExpr) : BinaryExpr :=
  actionExpr p (showForm (readInt m))

/-- A strictly positive number of factors. Index j represents j+1. -/
def factorsExpr (p : BinaryExpr) : Nat → BinaryExpr
  | 0 => p
  | j+1 => .prod (factorsExpr p j) p

/-- The two slots are x and y. -/
def quadExpr (m : Int) : BinaryExpr :=
  .pair (factorsExpr (.var 1) 1) (.bar (copiesExpr m (factorsExpr (.var 0) 1)))

def formExpr (p r s : Int) : BinaryExpr :=
  .prod (.prod (.prod (.prod (quadExpr p) (quadExpr r))
    (quadExpr (p*r))) (quadExpr s)) (quadExpr (p*s))

/-- Called only with k positive. The predecessor chooses k factors on
    the left. The inequality excludes the neutral first witness. -/
def barrierMatrix (p r s : Int) (k : Nat) : Matrix 2 :=
  .both (.neg (.eqn (.var 0) .zero))
    (.eqn (factorsExpr (formExpr p r s) (k-1))
      (copiesExpr (p^(2*k+1)) (factorsExpr (.var 0) (10*k))))

def tally (X : Fin 2 → Term) (p : BinaryExpr) : Int :=
  weight (interpret a X p)

theorem tally_prod (X : Fin 2 → Term) (p q : BinaryExpr) :
    tally X (.prod p q) = tally X p * tally X q := by
  simp only [tally, interpret, translate_law, weight, Int.one_mul]

theorem tally_copies (X : Fin 2 → Term) (m : Int) (p : BinaryExpr) :
    tally X (copiesExpr m p) = m * tally X p := by
  rw [tally, copiesExpr, interpret_action, translate_action, weight_onto]
  rfl

theorem tally_factors (X : Fin 2 → Term) (p : BinaryExpr) (j : Nat) :
    tally X (factorsExpr p j) = tally X p ^ (j+1) := by
  induction j with
  | zero => rw [factorsExpr, Int.pow_one]
  | succ j ih => rw [factorsExpr, tally_prod, ih, Int.pow_succ _ (j+1)]

theorem tally_quad (X : Fin 2 → Term) (m : Int) :
    tally X (quadExpr m) = weight (X 1)^2 - m * weight (X 0)^2 := by
  rw [quadExpr, tally, interpret, weight, interpret, reflected]
  change tally X (factorsExpr (.var 1) 1) +
    -tally X (copiesExpr m (factorsExpr (.var 0) 1)) = _
  rw [tally_copies, tally_factors, tally_factors, Int.sub_eq_add_neg]
  rfl

theorem tally_form (X : Fin 2 → Term) (p r s : Int) :
    tally X (formExpr p r s) = barrierForm p r s (weight (X 0)) (weight (X 1)) := by
  simp only [formExpr, tally_prod, tally_quad, barrierForm]

theorem barrier_holds (X : Fin 2 → Term) (p r s : Int) (hk : k ≠ 0) :
    Holds a X (barrierMatrix p r s k) ↔
    weight (X 0) ≠ 0 ∧ barrierForm p r s (weight (X 0)) (weight (X 1)) ^ k =
      p ^ (2*k+1) * weight (X 0) ^ (10*k+1) := by
  unfold barrierMatrix
  simp only [Holds]
  apply and_congr (live_weight (X 0))
  rw [weight_iff]
  change tally X (factorsExpr (formExpr p r s) (k-1)) =
    tally X (copiesExpr (p^(2*k+1)) (factorsExpr (.var 0) (10*k))) ↔ _
  rw [tally_factors, tally_form, tally_copies, tally_factors, Nat.sub_add_cancel
    (show 1 ≤ k by omega)]
  exact Iff.rfl

theorem barrier_syntax (hd : ¬ d ≃ₛ c) (p r s : Int) (hk : k ≠ 0) :
    SomeAt d (barrierMatrix p r s k) ↔ barrierTest p r s k (weight d) := by
  rw [reference_spectrum hd]
  constructor
  · rintro ⟨X, ok, hits⟩
    exact ⟨_, _, (fits_weight d _).mp (hits 0), (fits_weight d _).mp (hits 1),
      (barrier_holds X p r s hk).mp ok⟩
  · rintro ⟨x, y, dx, dy, nx, eq⟩
    let X := fun i : Fin 2 => showForm (readInt (if i = 0 then x else y))
    have fx : weight (X 0) = x := weight_onto x
    have fy : weight (X 1) = y := weight_onto y
    refine ⟨X, (barrier_holds X p r s hk).mpr ?_, ?_⟩
    · rw [fx, fy]
      exact ⟨nx, eq⟩
    · intro i
      apply (fits_weight d _).mpr
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [fx]
        exact dx
      · rw [fy]
        exact dy

/-- A missing block is witnessed by one disjunct. The same two syntactic
    variables are reused. For an empty list the formula is contradictory. -/
theorem finite_barrier (L : List (Int × Nat))
    (test : ∀ b ∈ L, b.2 ≠ 0 ∧ ∃ r s : Int, ∀ u : Int,
      barrierTest b.1 r s b.2 u ↔ ¬ b.1 ^ b.2 ∣ u) :
    ∃ p : Matrix 2, ∀ d : Term, ¬ d ≃ₛ c →
      (SomeAt d p ↔ ¬ ∀ b ∈ L, b.1 ^ b.2 ∣ weight d) := by
  induction L with
  | nil =>
    refine ⟨.neg (.eqn .zero .zero), fun d _ => ?_⟩
    exact iff_of_false (fun ⟨_, no⟩ => no (.refl c))
      (fun no => no (fun _ bad => False.elim (List.not_mem_nil bad)))
  | cons b L ih =>
    obtain ⟨k, r, s, ok⟩ := test b (List.mem_cons_self ..)
    obtain ⟨q, hq⟩ := ih (fun t ht => test t (List.mem_cons_of_mem _ ht))
    refine ⟨.either (barrierMatrix b.1 r s b.2) q, fun d hd => ?_⟩
    rw [some_either, barrier_syntax hd _ _ _ k, ok, hq d hd, List.forall_mem_cons]
    constructor
    · rintro (left|right) both
      · exact left both.1
      · exact right both.2
    · intro missing
      by_cases yes : b.1 ^ b.2 ∣ weight d
      · exact .inr (fun rest => missing ⟨yes, rest⟩)
      · exact .inl yes

end Splitting.Logic
