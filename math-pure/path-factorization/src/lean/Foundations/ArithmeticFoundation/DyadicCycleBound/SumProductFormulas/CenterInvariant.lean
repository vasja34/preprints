-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.BoxEmpty
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.InrGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

structure MatrixSubmoduleSrcData where
  (T' l T H π b ratFuncSubmodule SubmoduleMatrixCondition matrixValFrameCellsData k₀ : ℕ)
  ε : BinaryVector T' × BinaryVector (l + 1) ≃+ BinaryVector T
  (TwoNegCondition Ls submoduleMatchingTransfer : Type)
  [i1_impl : Fintype TwoNegCondition] [i2_impl : Fintype Ls] [i3_impl : Fintype submoduleMatchingTransfer]
  ψ : (BinaryVector T × Fin (H + 1) × Fin π → Fin b → F) → BinaryVector T × Fin (H + 1) × Fin π →
    BinaryVector T × (Fin (H + 1) × Fin π ⊕ Fin ratFuncSubmodule)
  cn : Fin (H + 1) × Fin π ⊕ Fin SubmoduleMatrixCondition × Bool ⊕ Fin matrixValFrameCellsData ↪ BinaryVector T
attribute [instance] MatrixSubmoduleSrcData.i1_impl MatrixSubmoduleSrcData.i2_impl MatrixSubmoduleSrcData.i3_impl

namespace MatrixSubmoduleSrcData
variable (𝓛 : MatrixSubmoduleSrcData)
abbrev MatrixSubmodule := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev MatrixCenterInvariant := BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData)
abbrev MatrixSubmoduleCenterInvariant := BinaryVector 𝓛.T × Fin (𝓛.H + 1) × 𝓛.TwoNegCondition
abbrev SubmoduleSubmonoidEnd := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev MatrixSubmoduleSumProductFormulas := Fin 𝓛.ratFuncSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition ⊕ Fin 𝓛.matrixValFrameCellsData
abbrev ValuationSubringValuationCondition := 𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer ⊕ Fin 𝓛.π ⊕ Fin 𝓛.ratFuncSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData
abbrev Cc := 𝓛.TwoNegCondition × 𝓛.Ls ⊕ 𝓛.ValuationSubringValuationCondition × (Bool ⊕ 𝓛.SubmoduleSubmonoidEnd)
abbrev SubmonoidEndCenterInvariant := 𝓛.Cc ⊕ 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × BinaryVector 𝓛.l
abbrev SubalgebraValuationSubring := Fin 𝓛.H × Fin 𝓛.π × BinaryVector 𝓛.l
abbrev SubringMvPolynomial := BinaryVector 𝓛.T → 𝓛.MatrixSubmodule × BinaryVector 𝓛.l → F
abbrev SubalgebraMatrixSubmodule := BinaryVector 𝓛.T → Fin 𝓛.π × BinaryVector 𝓛.l → F
abbrev SubalgebraCenterInvariant := BinaryVector 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1) → F
abbrev ValuationSubringInProof := BinaryVector (𝓛.l + 1) × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData)
abbrev SubmoduleValuationCondition := 𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × BinaryVector (𝓛.l + 1)

def toFunSuccAbove (c : Fin (𝓛.H + 1)) : 𝓛.SubringMvPolynomial ≃ 𝓛.SubalgebraMatrixSubmodule × (BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def encodeBoundMaskedFourVertexModel (n : 𝓛.MatrixCenterInvariant) : 𝓛.SubmoduleSubmonoidEnd → F := Sum.elim n.1 (𝓛.cn n.2)
def submoduleCenterInvariant (x : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) (o : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData)) : SubmoduleIdealMvPowerSeries (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def mulMemOfReal (s : F) (x : BinaryVector 𝓛.T → 𝓛.ValuationSubringInProof → F) : 𝓛.SubringMvPolynomial := fun g p => 𝓛.submoduleCenterInvariant x (g, .inl p.1) (Fin.cons s p.2)
def InjectiveInlCondition : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | normedFieldEqNorm (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, normedFieldEqNorm (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → normedFieldEqNorm (k o) = p.1
def MatrixSubmoduleSubmoduleConditionCenterInvariant (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (BinaryVector 𝓛.T → 𝓛.MatrixSubmodule × Fin 𝓛.b ⊕ (𝓛.MatrixSubmodule ⊕ 𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) × Kv → F) → SubmoduleAddMonoidAlgebraFrame,
    @SubalgebraVal Val.aevalEqZeroSValid _ _ (c * card 𝓛.MatrixSubmodule * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def elimExtend (x : 𝓛.SubmonoidEndCenterInvariant → F) (sl : (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F) (i : 𝓛.ValuationSubringValuationCondition) (j : BinaryVector (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def oneLeValuation (Φ : (BinaryVector 𝓛.T → 𝓛.TwoNegCondition × 𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (x : BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ sl : BinaryVector 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F,
    adjoinEqTop (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (submoduleBoth (fun g (p : 𝓛.ValuationSubringValuationCondition × ((Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ BinaryVector (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.elimExtend (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end MatrixSubmoduleSrcData

def submodulePrImpl {T : ℕ} {J submoduleValuationCondition : Type} [Fintype J] (E : (submoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (x : BinaryVector T → J × submoduleValuationCondition → F) : SubmoduleAddMonoidAlgebraFrame :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure ShapeKindData (𝓛 : MatrixSubmoduleSrcData) where
  leCiSupBddAboveRangeLe : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.Ls → F
  src : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option 𝓛.MatrixCenterInvariant

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛)
def matrixSubmoduleSubmodule (n : 𝓛.MatrixCenterInvariant) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def centerInvariant (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) : Fin 𝓛.b → F := valuationLeOne 𝓛.b ((p.matrixSubmoduleSubmodule (o.1, .inl o.2)).elim 0 Fin.val)
def SubringLamCondition : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.matrixSubmoduleSubmodule (g, .inl q) ≠ none) ∧ (∀ g a, p.matrixSubmoduleSubmodule (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) = none ↔ p.matrixSubmoduleSubmodule (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule | p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) (w : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) : SubmoduleAddMonoidAlgebraFrame :=
  ∑ y : BinaryVector 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → SubmoduleIdealMvPowerSeries (𝓛.l + 1),
    adjoinEqTop (∀ t, p.matrixSubmoduleSubmodule (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.leCiSupBddAboveRangeLe j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def submoduleGetLeftBind (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) : 𝓛.ValuationSubringValuationCondition → Option 𝓛.MatrixCenterInvariant :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.centerInvariant o = (g, .inr r) ∧ p.matrixSubmoduleSubmodule (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.matrixSubmoduleSubmodule (g, .inr u) = some c then some (g, .inr u) else none))
def valuationBoundCharTwoMid (c : Fin (𝓛.H + 1)) (g : BinaryVector 𝓛.T) : 𝓛.Cc → F :=
  Sum.elim (fun k => p.leCiSupBddAboveRangeLe (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => adjoinEqTop (p.submoduleGetLeftBind c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.submoduleGetLeftBind c g k.1).elim 0 𝓛.encodeBoundMaskedFourVertexModel)
def submoduleSumProductFormulas (s : F) (γ : 𝓛.SubalgebraCenterInvariant) (x sg : 𝓛.SubringMvPolynomial) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ g j, (∀ q, sg g (q, j) = existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) (fun o => x o.1 (o.2, j)) (g, .inr r))
def submoduleZMod (γ : 𝓛.SubalgebraCenterInvariant) (w : BinaryVector 𝓛.T × Fin 𝓛.matrixValFrameCellsData → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ g j, (∀ r, p.matrixSubmoduleSubmodule (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def comapIffValuation (c : Fin (𝓛.H + 1)) (z : 𝓛.SubalgebraCenterInvariant × 𝓛.SubalgebraMatrixSubmodule × 𝓛.SubalgebraMatrixSubmodule) (g : BinaryVector 𝓛.T) : 𝓛.SubmonoidEndCenterInvariant → F :=
  Sum.elim (p.valuationBoundCharTwoMid c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def submoduleMatrixSubmodule (g : BinaryVector 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleMatchingTransfer × Option 𝓛.SubmoduleSubmonoidEnd) ⊕
    (𝓛.MatrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixValFrameCellsData) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.leCiSupBddAboveRangeLe (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.encodeBoundMaskedFourVertexModel n))
    fun k => (p.matrixSubmoduleSubmodule (g, k.1)).elim 0 fun c => k.2.elim 1 (valuationLeOne 𝓛.b c)
end ShapeKindData

structure GoodCardBoundSubmoduleSrcData (𝓛 : MatrixSubmoduleSrcData) (x : ℕ) where
  good : (BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  card_bound_card_condition : (BinaryVector 𝓛.T → Fin 𝓛.k₀ → F) → ShapeKindData 𝓛
  ok : ∀ κ, good κ → (card_bound_card_condition κ).SubringLamCondition
  fn : SubmoduleCard (x * 2 ^ 𝓛.T) fun (κ : BinaryVector 𝓛.T × Fin 𝓛.k₀ → F) (y : BinaryVector 𝓛.T × Option _) =>
    adjoinEqTop (good fun g k => κ (g, k)) * y.2.elim 1 ((card_bound_card_condition fun g k => κ (g, k)).submoduleMatrixSubmodule y.1)

def GoodCardBoundSubmoduleSrcData.natDegreeIdentity {𝓛 : MatrixSubmoduleSrcData} {x : ℕ} (P : GoodCardBoundSubmoduleSrcData 𝓛 x) (w : BinaryVector 𝓛.T × Fin 𝓛.matrixValFrameCellsData → SubmoduleIdealMvPowerSeries (𝓛.l + 1))
    (subalgebraMatrix : Fin (𝓛.H + 1) → (BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F) → (BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F) → (BinaryVector 𝓛.T → 𝓛.SubalgebraValuationSubring → F) → SubmoduleAddMonoidAlgebraFrame)
    (xl ofRealMulVec : 𝓛.SubringMvPolynomial) : SubmoduleAddMonoidAlgebraFrame :=
  aevalNeIdeal 𝓛.toFunSuccAbove (fun (γ : 𝓛.SubalgebraCenterInvariant) x s => adjoinEqTop (P.good fun g k => γ g (.inl k)) *
      ((P.card_bound_card_condition fun g k => γ g (.inl k)).submoduleZMod γ w * (P.card_bound_card_condition fun g k => γ g (.inl k)).submoduleSumProductFormulas 0 γ x s))
    (fun γ x s => (P.card_bound_card_condition fun g k => γ g (.inl k)).submoduleSumProductFormulas 1 γ x s)
    (fun c z => subalgebraMatrix c ((P.card_bound_card_condition fun g k => z.1 g (.inl k)).comapIffValuation c z)) xl ofRealMulVec

end
end ArithmeticProofFramework.DyadicCycleBound
