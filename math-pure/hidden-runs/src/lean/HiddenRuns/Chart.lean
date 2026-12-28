module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace HiddenRuns

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


theorem intersect_loss (Z A B : L) :
    val Z - val (Z ⊓ (A ⊓ B)) ≤ val Z - val (Z ⊓ A) + (val Z - val (Z ⊓ B)) := by
  have h : (Z ⊓ A) ⊔ (Z ⊓ B) ≤ Z := sup_le inf_le_left inf_le_left
  have eq := val_sup_add_val_inf (Z ⊓ A) (Z ⊓ B)
  rw [inf_assoc, inf_left_comm A, ← inf_assoc Z Z, inf_idem] at eq
  linarith [strict.monotone h]

theorem simultaneous (Z : L) (xs : List L) :
    val Z - val (Z ⊓ xs.foldr (· ⊓ ·) ⊤) ≤ (xs.map fun a => val Z - val (Z ⊓ a)).sum := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr,List.map_cons,List.sum_cons]
    exact (intersect_loss Z a _).trans (add_le_add le_rfl ih)

theorem half_remains (Z : L) (xs : List L)
    (budget : (xs.map fun a => val Z - val (Z ⊓ a)).sum ≤ val Z/2) :
    val Z/2 ≤ val (Z ⊓ xs.foldr (· ⊓ ·) ⊤) := by
  linarith [simultaneous Z xs]

theorem support_penalty {x y r : ℝ} (constraint : r ≤ x*y) :
    r - x^2/2 ≤ y^2/2 := by
  nlinarith [sq_nonneg (x-y)]

def mixValue (u v a b c e : ℝ) :=
  (1-e)*u + e*v - ((1-e)^2 * a + 2*e*(1-e)*c + e^2*b)/2

theorem tree_update (u v a b c e : ℝ) :
    mixValue u v a b c e = (1-e)*(u-a/2)+e*(v-c+a/2)-e^2*(a+b-2*c)/2 := by
  unfold mixValue
  ring

theorem tree_lower {u v a b c e D C : ℝ} (e0 : 0 ≤ e)
    (average : D ≤ v-c+a/2) (diameter : a+b-2*c ≤ 2*C) :
    (1-e)*(u-a/2)+e*D-e^2*C ≤ mixValue u v a b c e := by
  rw [tree_update]
  linarith [mul_le_mul_of_nonneg_left average e0,mul_le_mul_of_nonneg_left diameter (sq_nonneg e)]

theorem potential_sum (p : ℕ → ℝ) (u : ℕ → ℝ) (D : ℝ)
    (gain : ∀ n : ℕ, (n+1:ℝ)*p (n+1) ≥ (n:ℝ)*p n + D - u n) (n : ℕ) :
    (n:ℝ)*D - ∑ i ∈ Finset.range n, u i ≤ (n:ℝ)*p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [gain n]

end HiddenRuns
