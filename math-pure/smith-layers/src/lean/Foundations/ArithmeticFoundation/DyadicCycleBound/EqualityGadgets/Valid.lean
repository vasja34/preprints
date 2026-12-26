-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

abbrev DualNumber := Bool ⊕ Unit → F

def encodeBoundMaskedFourVertexModel (b : DualNumber) : Bool ⊕ Bool :=
  if b (.inl false) = 1 then .inr false else if b (.inl true) = 1 then .inr true else .inl (b (.inr ()) = 1)
def Valid (b : DualNumber) : Prop :=
  (b (.inl false) = 1 → b (.inl true) = 0 ∧ b (.inr ()) = 0) ∧ (b (.inl true) = 1 → b (.inr ()) = 0)
def ActValidCondition (act : Prop) (b : DualNumber) : Prop := (act → Valid b) ∧ (¬ act → b = 0)

lemma sum_eq_add_valid {K : Type} [AddCommMonoid K] (f : F → K) : ∑ t, f t = f 0 + f 1 := Fin.sum_univ_two f
lemma sum_eq_elim_valid {K : Type} [AddCommMonoid K] (f : DualNumber → K) :
    ∑ b, f b = ∑ u : F, ∑ v : F, ∑ w : F, f (Sum.elim (fun c => cond c v u) fun _ => w) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun b => (b (.inl false), b (.inl true), b (.inr ())),
    fun p => Sum.elim (fun c => cond c p.2.1 p.1) fun _ => p.2.2, fun b => by ext ((_ | _) | _) <;> rfl,
    fun _ => rfl⟩ _ _ fun b => by congr 1; ext ((_ | _) | _) <;> rfl

variable (ψ : Bool ⊕ Bool → SubmoduleAddMonoidAlgebraFrame) (act : Prop)
def matrixValid (s : ThreeSymbols) : SubmoduleAddMonoidAlgebraFrame :=
  if act then s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b) else adjoinEqTop (s = none)
def submoduleValid (b : DualNumber) : SubmoduleAddMonoidAlgebraFrame := adjoinEqTop (ActValidCondition act b) * if act then ψ (encodeBoundMaskedFourVertexModel b) else 1

variable {ψ act}
lemma act_matrix {D i : ℕ} {p : AddMonoidAlgebraData} {I : Prop}
    (h : ConstVarSaturationData D i p I fun s => s.elim (ψ (.inl false) + ψ (.inl true)) fun b => ψ (.inr b)) :
    ConstVarSaturationData D i p (act → I) (matrixValid ψ act) := by
  unfold matrixValid
  by_cases ha : act
  · simpa only [ha, ite_true, forall_true_left] using h
  · simpa only [ha, ite_false, false_imp_iff] using ConstVarSaturationData.sum_small_gt p

lemma matrix_eq_inl_valid (s : ThreeSymbols) :
    matrixValid ψ act s = ∑ b : DualNumber, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * submoduleValid ψ act b := by
  rw [sum_eq_elim_valid]
  by_cases ha : act <;> rcases s with _ | _ | _ <;>
    simp [sum_eq_add_valid, matrixValid, submoduleValid, ActValidCondition, Valid, encodeBoundMaskedFourVertexModel, ha, funext_iff]

lemma submodule_eq_zero_valid {b : DualNumber} (h0 : b (.inl false) = 1) (h1 : b (.inl true) = 1) : submoduleValid ψ act b = 0 := by
  have : ¬ ActValidCondition act b := fun h => by
    by_cases ha : act
    · simpa [h1] using ((h.1 ha).1 h0).1
    · simp [h.2 ha] at h0
  simp [submoduleValid, this]

lemma inl_identity_valid {b : DualNumber} (h : (encodeBoundMaskedFourVertexModel b).isRight) : b (.inl false) = 1 ∨ b (.inl true) = 1 := by
  unfold encodeBoundMaskedFourVertexModel at h; split_ifs at h <;> simp_all

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
