-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.NormFlags
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma val_gt_to_fun_inl {ι κ : Type} {f : (ι → F) → F} {g : (κ → F) → ι → F} (hf : CompCondition f) (hg : ∀ i, CompCondition (g · i)) :
    CompCondition fun x => f (g x) :=
  let ⟨i, φ, e⟩ := hf
  let ⟨j, ψ, e'⟩ := hg i
  ⟨j, φ ∘ ψ, fun x => (e _).trans (congrArg φ (e' x))⟩

lemma StarCastGtCondition.lift_val [V : Val] {T s α : ℕ} {ι I : Type} {Φ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (H : @StarCastGtCondition Val.aevalEqZeroSValid _ _ _ s α Φ) :
    StarCastGtCondition s α Φ := StarCastGtCondition.lift' (V := Val.aevalEqZeroSValid) (fun t => Empty.elim t) H

lemma card_identity_to_fun_inl (T : ℕ) (A : Type) [Fintype A] : card (BinaryVector T → A → F) = 2 ^ (card A * 2 ^ T) := by
  simp [pow_mul]

lemma sum_le_card_to_fun_inl {D T m : ℕ} {A : Type} [Fintype A] {f : (BinaryVector T → A → F) → SubmoduleAddMonoidAlgebraFrame}
    (hf : ∀ u, idealEqLog D (f u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, idealEqLog D (f u) ≤ 2 ^ ((m + card A) * 2 ^ T) := by
  rw [add_comm, add_mul]
  exact sum_le_pow_index (card_identity_to_fun_inl T A).le hf

def toFunInlSumProductFormulas (X S S' : Type) : (X → S ⊕ S' → F) ≃ (X → S → F) × (X → S' → F) where
  toFun a := (fun g s => a g (.inl s), fun g s => a g (.inr s))
  invFun p g := Sum.elim (p.1 g) (p.2 g)
  left_inv a := by ext g (s | s) <;> rfl
  right_inv _ := rfl

lemma submodule_identity_to_fun_inl {X S S' : Type} (a b : X → S ⊕ S' → F) :
    (adjoinEqTop (a = b) : SubmoduleAddMonoidAlgebraFrame) = adjoinEqTop ((toFunInlSumProductFormulas X S S' a).1 = (toFunInlSumProductFormulas X S S' b).1) *
      adjoinEqTop ((toFunInlSumProductFormulas X S S' a).2 = (toFunInlSumProductFormulas X S S' b).2) := by
  rw [mul_identity_tactic_sign_type, ← Prod.ext_iff, (toFunInlSumProductFormulas X S S').apply_eq_iff_eq]

lemma card_in_proof_to_fun_inl [Val] {T : ℕ} {κ S : Type} [Fintype S] (l r : S → κ) :
    ArgCondition (card S) 0 fun x : BinaryVector T → κ → F => adjoinEqTop ((fun g s => x g (l s)) = fun g s => x g (r s)) :=
  (StarCastGtCondition.det_log (submodule_gt fun s : S => submodule_gt_arg_comp (.exists_arithmetic_abelian_heights (l s)) (.exists_arithmetic_abelian_heights (r s)) (.exists_arithmetic_abelian_heights (r s)) fun a b _ => a = b)).mono
    (by simp) le_rfl fun _ x => by simp only [prod_identity, funext_iff]

namespace SubmoduleSpanConditionNormFlags
variable {frameInProof : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T] {Φ Φ' : Z → T → T → SubmoduleAddMonoidAlgebraFrame}

lemma mv_polynomial_identity_sign_type_acc (H : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ') (T' : Type) [Fintype T'] :
    SubmoduleSpanConditionNormFlags frameInProof h i k c (fun z (a b : T × T') => Φ z a.1 b.1 * adjoinEqTop (a.2 = b.2))
      fun z a b => Φ' z a.1 b.1 * adjoinEqTop (a.2 = b.2) :=
  ((comap_algebra_map (m := 0) (A := Unit) H (fun _ (a b : T') _ => adjoinEqTop (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl) fun _ _ _ => by simpa using one_bound_add_monoid_algebra_sign_type _).frame_gt (.prodComm T T')).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]

lemma icc_bound (H : SubmoduleSpanConditionNormFlags frameInProof h i k c Φ Φ') (r : Z' → Z) {M : Z' → SubmoduleAddMonoidAlgebraFrame} (hM : ∀ z, SignTypeExactsCondition (M z)) :
    SubmoduleSpanConditionNormFlags frameInProof h i k c (fun z a b => Φ (r z) a b * M z) fun z a b => Φ' (r z) a b * M z :=
  ((comap_algebra_map (m := 0) (A := Unit) H (fun z (_ _ : Unit) _ => M z) (fun z _ _ _ => r z)
    (fun z _ _ _ => (hM z).ep_impl) fun z _ _ => by simpa using (hM z).filter_le_b).frame_gt (Equiv.punitProd T).symm).congr
    (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end SubmoduleSpanConditionNormFlags

end
end ArithmeticProofFramework.DyadicCycleBound
