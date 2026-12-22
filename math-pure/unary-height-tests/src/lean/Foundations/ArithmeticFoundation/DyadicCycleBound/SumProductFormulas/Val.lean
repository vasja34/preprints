-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.TacticSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  matrixSumProductFormulas : Type
  [fin : Fintype matrixSumProductFormulas]
  var : matrixSumProductFormulas → ℕ
  φ : matrixSumProductFormulas → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.aevalEqZeroSValid : Val := ⟨0, Empty, nofun, nofun⟩
def Val.SubringLamCondition (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.matrixSumProductFormulas, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.SrcCompatAevalIffTgtData (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.matrixSumProductFormulas) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.matrixSumProductFormulas, V'.SrcCompatAevalIffTgtData (V.var t) (V.φ t)

section
variable [V : Val]
abbrev NumberFieldFinrankConditionVal := Fin 3 ⊕ Fin V.a
abbrev MatrixOverCondition := ((Fin 3 → F) → SignType) ⊕ V.matrixSumProductFormulas × (F → F) × (Fin V.a → F → F)
def MatrixOverCondition.ev (f : MatrixOverCondition) (v : NumberFieldFinrankConditionVal → F) : SubmoduleAddMonoidAlgebraFrame :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def HasSubmoduleBound {ι : Type} (s : ℕ) (Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (A addSubgroupLam : Type) (_ : Fintype A) (_ : Fintype addSubgroupLam) (arg : addSubgroupLam → NumberFieldFinrankConditionVal → ι ⊕ A) (rel : addSubgroupLam → MatrixOverCondition),
    card A ≤ s ∧ card addSubgroupLam ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def SubalgebraVal {T : ℕ} {ι : Type} (s : ℕ) (Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (A addSubgroupLam : Type) (_ : Fintype A) (_ : Fintype addSubgroupLam) (arg : addSubgroupLam → NumberFieldFinrankConditionVal → BinaryVector T × (ι ⊕ A)) (rel : addSubgroupLam → MatrixOverCondition),
    card A ≤ s ∧ card addSubgroupLam ≤ s ∧ ∀ x, Θ x = ∑ u : BinaryVector T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def StarCastGtCondition {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (BinaryVector T → D ⊕ ι → F) → SubmoduleAddMonoidAlgebraFrame) (d : I → BinaryVector T → D → F), card D ≤ α ∧ SubalgebraVal s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev ArgCondition {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop := StarCastGtCondition s α fun _ : Unit => Φ

abbrev SubmoduleIdealMvPowerSeries (l : ℕ) := BinaryVector l → F
def SubmoduleBinaryPolynomial {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  HasSubmoduleBound s fun x : ι × BinaryVector l → F => f fun i p => x (i, p)
end

abbrev SubmoduleValCondition {ι : Type} (s : ℕ) (Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame) : Prop := @HasSubmoduleBound Val.aevalEqZeroSValid ι s Φ
def SubmoduleCard {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  SubmoduleValCondition s fun x : ι ⊕ κ → F => adjoinEqTop ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end ArithmeticProofFramework.DyadicCycleBound
