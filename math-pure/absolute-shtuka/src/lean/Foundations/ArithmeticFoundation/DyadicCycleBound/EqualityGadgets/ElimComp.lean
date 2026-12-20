-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.ImpIntermediateField

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]

def InlConditionElimComp {R : Type} (a : Bool ⊕ R → F) (s : ThreeSymbols) : Prop := ∀ c, a (.inl c) = adjoinEqTop (s = some c)
def hvImpl {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def AddSubgroupSubmoduleCondition (D i : ℕ) (p : AddMonoidAlgebraData) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × AddSubgroupInProof x' w → F) → SubmoduleAddMonoidAlgebraFrame,
  (∀ b, HasSubmoduleBound s (A b)) ∧ (∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ hvImpl a ≤ 1) ∧
  (∀ y : Bool × Bool × AddSubgroupInProof x' w → F, ConstVarSaturationData D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, adjoinEqTop (InlConditionElimComp a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, CutOutInWeightImpl (fun q : Bool × Bool × AddSubgroupInProof x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * hvImpl a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev SubmoduleElimComp (x w : ℕ) := Bool × Σ c : Fin (x + 2), AddSubgroupInProof c w
def AddSubgroupSubmoduleConditionElimComp (D i : ℕ) (p : AddMonoidAlgebraData) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (AddSubgroupInProof x w ⊕ SubmoduleElimComp x w) ⊕ Bool × AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame,
  (∀ b, HasSubmoduleBound s (A b)) ∧ (∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hvImpl a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hvImpl a) ∧
  (∀ (y : Bool → AddSubgroupInProof x w → F) t, ConstVarSaturationData D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, adjoinEqTop (InlConditionElimComp a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, CutOutInWeightImpl (Sum.elim (fun q : Bool × (AddSubgroupInProof x w ⊕ SubmoduleElimComp x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × AddSubgroupInProof x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end ArithmeticProofFramework.DyadicCycleBound
