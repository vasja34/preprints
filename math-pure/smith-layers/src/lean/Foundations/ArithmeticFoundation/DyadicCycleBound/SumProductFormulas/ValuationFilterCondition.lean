-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPConditionValFrameCellsData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
variable {𝓛 : MatrixSubmoduleSrcData}

abbrev MatrixValuationFilterCondition (𝓛 : MatrixSubmoduleSrcData) := BinaryVector 𝓛.T → BinaryVector (𝓛.l + 1) × Fin 𝓛.matrixValFrameCellsData → F

def valuationSubringValuationFilterCondition (δ : MatrixValuationFilterCondition 𝓛) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else ofRealMulVec) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def uniformMordellCountSharpEqRoot (δ : MatrixValuationFilterCondition 𝓛) (a : BinaryVector 𝓛.T × Fin 𝓛.matrixValFrameCellsData) : SubmoduleIdealMvPowerSeries (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma submodule_identity_valuation_filter_condition (δ : MatrixValuationFilterCondition 𝓛) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) : (fun a => 𝓛.submoduleCenterInvariant (valuationSubringValuationFilterCondition δ xl ofRealMulVec) (a.1, .inr a.2)) = uniformMordellCountSharpEqRoot δ := rfl

lemma valuation_subring_identity_valuation_filter_condition (δ : MatrixValuationFilterCondition 𝓛) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) (s : F) : 𝓛.mulMemOfReal s (valuationSubringValuationFilterCondition δ xl ofRealMulVec) = if s = 0 then xl else ofRealMulVec := by
  funext g p
  simp [MatrixSubmoduleSrcData.mulMemOfReal, MatrixSubmoduleSrcData.submoduleCenterInvariant, valuationSubringValuationFilterCondition]

def ValuationFilterConditionSumProductFormulas (x : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) : Prop :=
  ∀ g (p : BinaryVector (𝓛.l + 1) × 𝓛.MatrixSubmodule), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma valuation_subring_iff_valuation_filter_condition (δ : MatrixValuationFilterCondition 𝓛) (xl ofRealMulVec : 𝓛.SubringMvPolynomial) : ValuationFilterConditionSumProductFormulas (valuationSubringValuationFilterCondition δ xl ofRealMulVec) ↔ xl = ofRealMulVec := by
  have ht : ∀ j : BinaryVector (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : BinaryVector (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [valuationSubringValuationFilterCondition, ht] using this
  · rintro rfl g p
    simp [valuationSubringValuationFilterCondition, ht]

lemma val_card : @SubalgebraVal Val.aevalEqZeroSValid _ _ (card 𝓛.ValuationSubringInProof) fun x : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F => adjoinEqTop (ValuationFilterConditionSumProductFormulas x) := by
  let _ := Val.aevalEqZeroSValid
  refine submodule_arg (prod_gt_arg_tag (submodule_gt fun p : BinaryVector (𝓛.l + 1) × 𝓛.MatrixSubmodule =>
    submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (0, (p.1, .inl p.2))) (CompCondition.exists_arithmetic_abelian_heights (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (CompCondition.exists_arithmetic_abelian_heights (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_identity, add_zero, ValuationFilterConditionSumProductFormulas]

lemma val_gt_pow {T s h₀ : ℕ} {ι : Type} {Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (H : @SubalgebraVal Val.aevalEqZeroSValid _ _ s Θ) :
    @SubalgebraVal Val.aevalEqZeroSValid _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.aevalEqZeroSValid
  refine submodule_arg (elim_gt_arg_tag (B := Fin h₀) (arg_rel_gt (f := fun x i => x (.inl i)) H fun _ => CompCondition.exists_arithmetic_abelian_heights _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma integral_bound_valuation_filter_condition {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → ℤ}
    (H : @StarCastGtCondition Val.aevalEqZeroSValid _ _ _ s α fun i x => (Ψ i x : SubmoduleAddMonoidAlgebraFrame)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.matrixValFrameCellsData)
    (hy : 10 * (h₀ + card 𝓛.ValuationSubringInProof + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) → SubmoduleAddMonoidAlgebraFrame, @SubalgebraVal Val.aevalEqZeroSValid _ _ y U ∧ ∀ i, ∃ δ : MatrixValuationFilterCondition 𝓛, ∀ xl ofRealMulVec, U (valuationSubringValuationFilterCondition δ xl ofRealMulVec) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * adjoinEqTop (xl = ofRealMulVec) + Ψ i (valuationSubringValuationFilterCondition δ xl ofRealMulVec) : ℤ) : SubmoduleAddMonoidAlgebraFrame) := by
  let _ := Val.aevalEqZeroSValid
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := BinaryVector (𝓛.l + 1) × Fin 𝓛.matrixValFrameCellsData)
    (by simpa using hD.trans hα)
  have hCellsIdentity := arg_rel_gt (f := fun x : 𝓛.ValuationSubringInProof → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact CompCondition.exists_arithmetic_abelian_heights _)
  refine ⟨_, submodule_arg (add_gt_arg_tag (val_gt_pow (h₀ := h₀) val_card) hCellsIdentity) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl ofRealMulVec => ?_⟩⟩
  have e : ∀ g a, valuationSubringValuationFilterCondition (fun g => Function.extend em (d i g) 0) xl ofRealMulVec g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, valuation_subring_iff_valuation_filter_condition]
  by_cases q : xl = ofRealMulVec <;> simp [q]

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPConditionValFrameCellsData
