module

public import UnaryHeights.Extensions.Free

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
open Function
namespace Free
variable (M : CompleteMeasuredSubmoduleSystem.{0} ℤ) (q : Nat.Primes)

theorem eval (x : Unit → M.W) : @arithmeticAction ℤ _ M.W _ M.mod Unit Unit _ (scalar q) x () = q.val • x () := by
  rw [@arithmetic_action_eq_sum ℤ _ M.W _ M.mod Unit Unit _ (scalar q) x (),Fintype.sum_unique]
  rw [show (default : Unit) = () from rfl]
  rw [scalar,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  exact @Nat.cast_smul_eq_nsmul ℤ M.W _ _ M.mod _ _

theorem cancel (h : ker M.toMeasuredSubmoduleSystem q = 0) : Injective (fun x : M.W => q.val • x) := by
  intro x y e
  have b : (⊥ : M.Sub Unit).comap (scalar q) ≤ ⊥ := M.strict h
  have t : (fun _ : Unit => x - y) ∈ ((⊥ : M.Sub Unit).comap (scalar q)).val := by
    rw [submodule_system_iff_arithmetic_action]
    change @arithmeticAction ℤ _ M.W _ M.mod Unit Unit _ (scalar q) (fun _ => x - y) = 0
    funext u
    cases u
    rw [eval,smul_sub,show q.val • x = q.val • y from e,sub_self]
    rfl
  have m : (fun _ : Unit => x - y) = 0 := b t
  exact sub_eq_zero.mp (congrFun m ())

theorem divides (h : defect M.toMeasuredSubmoduleSystem q = 0) : Surjective (fun x : M.W => q.val • x) := by
  intro x
  have b : (⊤ : M.Sub Unit) ≤ (⊤ : M.Sub Unit).map (scalar q) := M.strict h
  obtain ⟨y,_,e⟩ := spec_iff_top.mp (b (show (fun _ : Unit => x) ∈ (⊤ : M.Sub Unit).val from trivial))
  exact ⟨y (),(eval M q y).symm.trans (congrFun e ())⟩

theorem free_of_prime (h : ∀ q, ker M.toMeasuredSubmoduleSystem q = 0) : IsAddTorsionFree M.W := by
  suffices inj : ∀ n : ℕ, n ≠ 0 → Injective (fun x : M.W => n • x) by
    apply (isAddTorsionFree_iff _).mpr
    intro n hn x y _ eq
    exact inj n hn eq
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun g => (g rfl).elim
  | one => simp [Injective]
  | prime p hp => exact fun _ => cancel M ⟨p,hp⟩ (h _)
  | mul a b ha hb =>
    intro e x y eq
    simp only [mul_smul] at eq
    exact hb (right_ne_zero_of_mul e) (ha (left_ne_zero_of_mul e) eq)

def Local (A : ArithmeticGaussianGeometry) := ∀ p, IsAddTorsionFree (place A p).W ∧
  ∀ q : Nat.Primes, p ≠ q → Bijective (fun x : (place A p).W => q.val • x)

theorem regular (w : Weights) : Local (variant w) := by
  intro p
  let L := (place (variant w) p).toCompleteMeasuredSubmoduleSystem
  exact ⟨free_of_prime L (fun r => (scalar_law w p r).1),
    fun r ne => ⟨cancel L r (scalar_law w p r).1,divides L r ((scalar_law w p r).2.2 ne)⟩⟩

end Free
end LocalExtensions
