-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AccTerm
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

abbrev AddSubgroupInProof (x w : ℕ) := Fin x × Fin w
def condValCondition (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def submoduleValCondition {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ AddSubgroupInProof x w ⊕ Bool × AddSubgroupInProof (x + 1) w → F) → SubmoduleAddMonoidAlgebraFrame)
    (G : Bool → (Fin 4 × AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame) (X : Fin 4 × AddSubgroupInProof x w → F) (s : ThreeSymbols) : SubmoduleAddMonoidAlgebraFrame :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → AddSubgroupInProof (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (condValCondition v p.1) p.2))) fun b => G b X

def ArithmeticAbelianHeightsValCondition [Val] (D i : ℕ) (p : AddMonoidAlgebraData) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ AddSubgroupInProof x w ⊕ Bool × AddSubgroupInProof (x + 1) w → F) → SubmoduleAddMonoidAlgebraFrame)
    (G : Bool → (Fin 4 × AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame), (∀ c v, HasSubmoduleBound s (A c v)) ∧ (∀ b, HasSubmoduleBound s (G b)) ∧
    (∀ c v y, CoeffSupportCondition i (i + 1) (A c v y) ∧ idealEqLog D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, idealEqLog D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, ConstVarSaturationData D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (submoduleValCondition A G X)

def valValCondition (K x C C' β w : ℕ) : AddMonoidAlgebraData := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * logLeNatAbs w⟩

def ValConditionEqualityGadgets (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.SrcCompatAevalIffTgtData i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → ArithmeticAbelianHeightsValCondition D i (valValCondition K x C C' β w) x' w (K * w * logLeNatAbs w)

end
end ArithmeticProofFramework.DyadicCycleBound
