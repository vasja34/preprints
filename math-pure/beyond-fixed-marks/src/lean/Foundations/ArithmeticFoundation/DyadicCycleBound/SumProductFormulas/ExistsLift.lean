-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Val

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
noncomputable section

def MatrixOverCondition.intermediateFieldGt [V : Val] (f : MatrixOverCondition) (φ : NumberFieldFinrankConditionVal → F → F) : MatrixOverCondition :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma MatrixOverCondition.eval_identity_exists_lift [V : Val] (f : MatrixOverCondition) (φ : NumberFieldFinrankConditionVal → F → F) (v : NumberFieldFinrankConditionVal → F) :
    (f.intermediateFieldGt φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma MatrixOverCondition.exists_lift_impl {V V' : Val} (h : V.Le V') (f : @MatrixOverCondition V) :
    ∃ (f' : @MatrixOverCondition V') (r : @NumberFieldFinrankConditionVal V' → @NumberFieldFinrankConditionVal V), ∀ v, @MatrixOverCondition.ev V' f' (fun t => v (r t)) = @MatrixOverCondition.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, hvar, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [MatrixOverCondition.ev, Sum.elim_inl, Sum.elim_inr, hvar, hφ, e.injective.extend_apply]

lemma Val.val_in_proof_exists_lift (V : Val) : Val.aevalEqZeroSValid.Le V := fun t => t.elim

end
end ArithmeticProofFramework.DyadicCycleBound
