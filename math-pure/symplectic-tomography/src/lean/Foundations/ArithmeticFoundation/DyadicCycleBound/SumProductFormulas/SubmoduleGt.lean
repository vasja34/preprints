-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.PowerEstimates

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid
variable {ι : Type} {l cardFactorial : ℕ}

lemma submodule_gt_add_submodule_gt (sh : Fin l → ι) (u : BinaryVector l → ι) :
    SubmoduleCard (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have submodule_frame_sign_type := submodule_gt_nonempty (ι := ι ⊕ BinaryVector l) (σ := l + 1) (J := BinaryVector l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (CompCondition.exists_arithmetic_abelian_heights (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => CompCondition.exists_arithmetic_abelian_heights (.inr p)) fun p _ => CompCondition.exists_arithmetic_abelian_heights (.inl (u p))
  refine submodule_frame_sign_type.mono (by simp) fun x => propext_exacts_eq ?_
  simp only [funext_iff, forall_const]
  rfl

lemma submodule_gt_card_factorial (cardFactorialSumProductFormulas : Fin cardFactorial → ι) (c : Fin cardFactorial → F) :
    SubmoduleCard (5 * cardFactorial + 1) fun x (_ : Unit) => adjoinEqTop ((fun i => x (cardFactorialSumProductFormulas i)) = c) := by
  have cmp := DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const cardFactorial (ι := ι ⊕ Unit) (a := fun x i => x (.inl (cardFactorialSumProductFormulas i)) - c i) (b := fun _ => 0)
    (fun i => (CompCondition.exists_arithmetic_abelian_heights (Sum.inl (cardFactorialSumProductFormulas i))).map (· - c i)) (fun _ => CompCondition.const _) (CompCondition.const 1) (CompCondition.exists_arithmetic_abelian_heights (.inr ()))
  refine submodule_in_proof_const cmp fun x => propext_exacts_eq ?_
  have zero : normedFieldEqNorm (0 : Fin cardFactorial → F) = 0 := by simp [sum_identity]
  have gate : normedFieldEqNorm (fun i => x (.inl (cardFactorialSumProductFormulas i)) - c i) = normedFieldEqNorm (0 : Fin cardFactorial → F) ↔ (fun i => x (.inl (cardFactorialSumProductFormulas i))) = c := by
    simp only [injective_in_proof.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, iff_a_identity, Unique.forall_iff]

end
end ArithmeticProofFramework.DyadicCycleBound
