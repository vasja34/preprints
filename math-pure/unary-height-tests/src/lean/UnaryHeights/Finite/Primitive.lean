module

public import UnaryHeights.Finite.Quotient

@[expose] public section

/-! Pointwise interpretation of the positive primitive language.
The quotient may be infinite as a set. -/

noncomputable section
namespace HeightTest.Level
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions

set_option maxHeartbeats 900000
attribute [local instance high] SubmoduleSystem.mod Pi.Function.module
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) (n : ℕ)
variable {i j : Type} [Fintype i] [Fintype j]

theorem power_image :
    (⊤ : (Q A p n).Sub Unit).map (Depth.mul ((p.val ^ n : ℕ) : ℤ)) = ⊥ := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  apply Cut.inj (inclusion A p n)
  rw [Cut.image, Cut.top, Cut.bot, n_identity, n_identity, Depth.mul,
    A.subgroup_equiv_prod p _ ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem _
      (Int.natCast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero)),
    padicValInt.of_nat, Nat.multiplicity_prime_pow, sup_idem]

def multiply (z : (Q A p n).W) := @SMul.smul ℤ _ (Q A p n).mod.toSMul
  ((p.val ^ n : ℕ) : ℤ) z

theorem annihilated (z : (Q A p n).W) : multiply A p n z = 0 := by
  let u : Unit → (Q A p n).W := fun _ => z
  let t := Depth.mul ((p.val ^ n : ℕ) : ℤ)
  have h : arithmeticAction (Q A p n).W t u ∈
      ((⊤ : (Q A p n).Sub Unit).map t).1 := Submodule.mem_map.mpr ⟨u, trivial, rfl⟩
  unfold t at h
  rw [power_image] at h
  have b : arithmeticAction (Q A p n).W (Depth.mul ((p.val ^ n : ℕ) : ℤ)) u = 0 :=
    (Submodule.mem_bot ℤ).mp h
  rw [Depth.mul, arithmetic_action_identity_matrix, arithmetic_action_eq_linear_map] at b
  exact congrFun b ()

omit [Fintype j] in
theorem same_action (t r : Matrix j i ℤ) (z : i → (Q A p n).W) :
    arithmeticAction (Q A p n).W (t + ((p.val ^ n : ℕ) : ℤ) • r) z =
      arithmeticAction (Q A p n).W t z := by
  rw [arithmetic_action_identity_submodule_system, arithmetic_action_identity_matrix]
  funext k
  change arithmeticAction (Q A p n).W t z k +
    multiply A p n (arithmeticAction (Q A p n).W r z k) = _
  rw [annihilated, add_zero]

def holds : {j : Type} → [Fintype j] → Formula j → (j → (Q A p n).W) → Prop
  | _, _, .gen a, x => x ∈ (named A p n a).1
  | _, _, @SubmoduleEval.bot _ _ _ _ _, x => x = 0
  | _, _, @SubmoduleEval.inf _ _ _ _ g u v, x =>
    letI := g; holds u x ∧ holds v x
  | _, _, @SubmoduleEval.sup _ _ _ _ g u v, x =>
    letI := g; ∃ y, holds u y ∧ ∃ z, holds v z ∧ y + z = x
  | _, _, @SubmoduleEval.map _ _ _ _ _ g _ t u, x =>
    letI := g; ∃ y, holds u y ∧ arithmeticAction (Q A p n).W t y = x
  | _, _, @SubmoduleEval.comap _ _ _ _ _ g k t u, x =>
    letI := g; letI := k; holds u (arithmeticAction (Q A p n).W t x)

theorem meaning (e : Formula i) (z : i → (Q A p n).W) :
    z ∈ (read A p n e).1 ↔ holds A p n e z := by
  induction e with
  | gen => rfl
  | bot => rw [holds]; exact Submodule.mem_bot ℤ
  | inf e f h k =>
    change (z ∈ (read A p n e).1 ∧ z ∈ (read A p n f).1) ↔ _
    rw [holds, h, k]
  | sup e f h k =>
    change z ∈ ((read A p n e).1 ⊔ (read A p n f).1 : Submodule ℤ _) ↔ _
    simp only [holds, Submodule.mem_sup, h, k]
  | map t e h =>
    change z ∈ Submodule.map (arithmeticAction (Q A p n).W t) (read A p n e).1 ↔ _
    simp only [holds, Submodule.mem_map, h]
  | comap t e h =>
    rw [holds]
    exact h _

theorem equation (t : Matrix j i ℤ) (z : i → (Q A p n).W) :
    holds A p n ((SubmoduleEval.bot j).comap t) z ↔
    arithmeticAction (Q A p n).W t z = 0 := by
  rw [holds, holds]

theorem predicate (a : Label) (t : Matrix Unit i ℤ) (z : i → (Q A p n).W) :
    holds A p n ((SubmoduleEval.gen a).comap t) z ↔
    arithmeticAction (Q A p n).W t z ∈ (named A p n a).1 := by
  rw [holds, holds]

theorem existential (e : Formula (i ⊕ j)) (x : i → (Q A p n).W) :
    holds A p n (e.map (selImpl ℤ (Sum.inl : i → i ⊕ j))) x ↔
      ∃ y : j → (Q A p n).W, holds A p n e (Sum.elim x y) := by
  classical
  rw [holds]
  constructor
  · rintro ⟨z,h,rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    have eq : Sum.elim (arithmeticAction (Q A p n).W (selImpl ℤ
        (Sum.inl : i → i ⊕ j)) z) (z ∘ Sum.inr) = z := by
      funext a
      cases a <;> simp
    rwa [eq]
  · rintro ⟨y,h⟩
    refine ⟨Sum.elim x y, h, ?_⟩
    ext a
    simp

end HeightTest.Level
