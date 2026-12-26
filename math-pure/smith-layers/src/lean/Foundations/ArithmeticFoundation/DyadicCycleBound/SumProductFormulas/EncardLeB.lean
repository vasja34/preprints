-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.OwnBoth

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section

def powEqHasAntidiagonal (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (normedFieldEqNorm v : ℤ) - 2 ^ d)

abbrev SnocLast (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def submoduleEncardLeB {i d : ℕ} (φ : SnocLast i d → F) : SubmoduleAddMonoidAlgebraFrame := ∏ j : Fin (i + 1), mono j (powEqHasAntidiagonal d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma submodule_le_pow_encard_le_b (hD : 2 ^ d ≤ D) (φ : SnocLast i d → F) : idealEqLog D (submoduleEncardLeB φ) ≤ 2 ^ (i + 1) := by
  refine (prod_bound _ _).trans ?_
  have h : ∀ j : Fin (i + 1), idealEqLog D (mono j (powEqHasAntidiagonal d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine mono_bound ?_
    have h1 : ((normedFieldEqNorm fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast pow_strict_bound _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (normedFieldEqNorm fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [powEqHasAntidiagonal]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => value_nonneg _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma submodule_in_proof_encard_le_b (φ : SnocLast i d → F) : CoeffSupportCondition 0 (i + 1) (submoduleEncardLeB φ) :=
  CoeffSupportCondition.inl_mem_inr fun j _ => mono_in_proof_add_monoid_algebra_sign_type _ (Nat.zero_le _) j.2

lemma mono_eq_finsupp {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = normEqCastGt (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = normEqCastGt (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [normEqCastGt, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, normEqCastGt, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma mono_identity_encard_le_b (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : SubmoduleAddMonoidAlgebraFrame) := by
  cases s <;> simp [mono]

def ackBound (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def encardLeB (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : SnocLast i d) : F := valuationLeOne (d + 1) (ackBound d c p a.1) a.2

lemma ack_bound_identity_encard_le_b (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    normedFieldEqNorm (fun t => encardLeB d c p (j, t)) = ackBound d c p j := by
  refine k_identity (n := d + 1) (k := ackBound d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [ackBound, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [ackBound, Fin.snoc_castSucc]; omega

lemma encard_bound (h : c + m < 2 ^ d) : (encardLeB (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, ackBound d c p j = ackBound d c q j := fun j => by rw [← ack_bound_identity_encard_le_b h, ← ack_bound_identity_encard_le_b h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [ackBound] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [ackBound, Fin.snoc_last] at h1
    omega

lemma submodule_eq_mono (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    submoduleEncardLeB (encardLeB d c p) = normEqCastGt (matrixAddMonoidAlgebraSignType Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [submoduleEncardLeB, powEqHasAntidiagonal, ack_bound_identity_encard_le_b h, Fin.prod_univ_castSucc, ackBound, Fin.snoc_last, Fin.snoc_castSucc, matrixAddMonoidAlgebraSignType, ← mono_eq_finsupp]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem exists_sign_type_submodule {w : SubmoduleAddMonoidAlgebraFrame} (hD : 0 < D) (hn : idealEqLog D w ≤ 2 ^ m) (he : CoeffSupportCondition 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (SnocLast i d → F) → SignType, MatrixFinsuppCondition i (∑ φ, submoduleEncardLeB φ * (β φ : SubmoduleAddMonoidAlgebraFrame)) w := by
  obtain ⟨b, hb⟩ := indicator_identity_add_monoid_algebra_sign_type (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (encardLeB d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (encardLeB d (D * m)) (encard_bound h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(encard_bound h).extend_apply, submodule_eq_mono h, mono_identity_encard_le_b i (b p.1 p.2), mul_assoc]

end
end ArithmeticProofFramework.DyadicCycleBound.SignTypeExtendApplyTheory
