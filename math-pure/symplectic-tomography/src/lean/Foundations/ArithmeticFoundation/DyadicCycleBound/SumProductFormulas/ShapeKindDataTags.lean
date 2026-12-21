-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.SrcIsLeft
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.DifferentialEqAevalAeval

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

lemma sum_identity_shape_kind_data_tags {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → SubmoduleAddMonoidAlgebraFrame) :
    ∑ b, adjoinEqTop (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [value_eq_zero_convex_hull_perimeters fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, one_identity_equivalence_loc rfl, one_mul]

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} {p : ShapeKindData 𝓛} {w : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) → SubmoduleIdealMvPowerSeries (𝓛.l + 1)}

lemma submodule_eq_inr (s : F) (γ : 𝓛.SubalgebraCenterInvariant) (sg : 𝓛.SubringMvPolynomial) :
    p.submoduleSumProductFormulas s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = adjoinEqTop (sg = p.matrixEqAevalSrcIsLeft w s) *
      adjoinEqTop (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.matrixSubmoduleSrcIsLeft w (Fin.cons s j) (g, .inr r)) := by
  rw [submoduleSumProductFormulas, mul_identity_tactic_sign_type]
  refine propext_exacts_eq ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : BinaryVector 𝓛.T → 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1) → F) (t : BinaryVector 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition) : SubmoduleIdealMvPowerSeries (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma tags_identity (κ : BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) (β : BinaryVector 𝓛.T → 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1) → F) :
    p.submoduleZMod (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.matrixSubmoduleSrcIsLeft w (Fin.cons 0 j) (g, .inr r)) *
        adjoinEqTop (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.matrixSubmoduleSrcIsLeft w (Fin.cons 1 j) (g, .inr r))) =
    adjoinEqTop (β = p.limUnderAtTop w (tags β)) * adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [submoduleZMod, mul_identity_tactic_sign_type, mul_identity_tactic_sign_type, mul_identity_tactic_sign_type]
  refine propext_exacts_eq ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma submodule_eq_prod_shape_kind_data_tags (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) {y : BinaryVector 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → SubmoduleIdealMvPowerSeries (𝓛.l + 1)}
    {γ : 𝓛.SubalgebraCenterInvariant} (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k) :
    ∏ c, 𝓛.oneLeValuation (submodulePrImpl E) (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 1)).1)) =
      ∏ j, E (p.subInProof w y j) := by
  simp only [submodule_src_gt hp hψ hγ, submodulePrImpl, Fintype.prod_prod_type]
  exact prod_comm

lemma submodule_gt_elim_shape_kind_data_tags (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (κ : BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BinaryVector 𝓛.T → 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.SubringMvPolynomial,
      p.submoduleZMod (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.submoduleSumProductFormulas 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.submoduleSumProductFormulas 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.oneLeValuation (submodulePrImpl E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g),
            (𝓛.toFunSuccAbove c (sg c.castSucc)).1, (𝓛.toFunSuccAbove c (sg c.succ)).1)) *
          adjoinEqTop ((𝓛.toFunSuccAbove c (sg c.castSucc)).2 = (𝓛.toFunSuccAbove c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_identity_shape_kind_data_tags (p.limUnderAtTop w) tags (fun _ => rfl) fun y =>
    adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.subInProof w y j))
  have hLogBoundShapeKindDataTags := 𝓛.last_eq_prod (p.matrixEqAevalSrcIsLeft w 0) (p.matrixEqAevalSrcIsLeft w 1) fun c a b =>
    𝓛.oneLeValuation (submodulePrImpl E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g), a, b))
  have hdescShapeKindDataTags : adjoinEqTop (β = p.limUnderAtTop w (tags β)) * ∏ j, E (p.subInProof w (tags β) j) = adjoinEqTop (β = p.limUnderAtTop w (tags β)) *
      ∏ c, 𝓛.oneLeValuation (submodulePrImpl E) (p.comapIffValuation c (fun g => Sum.elim (κ g) (β g),
        (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 1)).1)) := by
    by_cases h : β = p.limUnderAtTop w (tags β)
    · rw [submodule_eq_prod_shape_kind_data_tags hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [value_eq_zero_convex_hull_perimeters h, zero_mul, zero_mul]
  rw [mul_left_comm, hdescShapeKindDataTags, ← mul_assoc, mul_comm (adjoinEqTop _) (adjoinEqTop _), ← tags_identity κ β, ← hLogBoundShapeKindDataTags, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [submodule_eq_inr, Sum.elim_inr]
  ring
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
