-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ElimCenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

def MatrixSubmoduleSrcData.matrixNeNatAbs (𝓛 : MatrixSubmoduleSrcData) (w : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) → SubmoduleIdealMvPowerSeries (𝓛.l + 1))
    (y : BinaryVector 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) (n : 𝓛.MatrixCenterInvariant) : SubmoduleIdealMvPowerSeries (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma cond_identity_src_is_left (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace ShapeKindData
variable {𝓛 : MatrixSubmoduleSrcData} (p : ShapeKindData 𝓛) (w : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData) → SubmoduleIdealMvPowerSeries (𝓛.l + 1))
  (y : BinaryVector 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition → SubmoduleIdealMvPowerSeries (𝓛.l + 1))

def matrixSubmoduleSrcIsLeft (j : BinaryVector (𝓛.l + 1)) : BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.ratFuncSubmodule) → F :=
  existsMatrixFull (fun _ => 1) (𝓛.ψ p.centerInvariant) fun o => w (o.1, .inl o.2) j
def matrixEqAevalSrcIsLeft (s : F) : 𝓛.SubringMvPolynomial := fun g k => p.matrixSubmoduleSrcIsLeft w (Fin.cons s k.2) (g, .inl k.1)
def limUnderAtTop (g : BinaryVector 𝓛.T) (k : 𝓛.MatrixSubmoduleSumProductFormulas × BinaryVector (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.matrixSubmoduleSrcIsLeft w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def subInProof (j : 𝓛.MatrixSubmoduleCenterInvariant) : 𝓛.SubmoduleValuationCondition → F := Sum.elim (p.leCiSupBddAboveRangeLe j) fun s => (p.src j s.1).elim 0 (𝓛.matrixNeNatAbs w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.SubalgebraCenterInvariant}

lemma matrix_submodule_eq_inl (hψ : p.InjCenterInvariantInjectiveIsLeft) (j : BinaryVector (𝓛.l + 1)) (o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule) :
    p.matrixSubmoduleSrcIsLeft w j (𝓛.ψ p.centerInvariant o) = w (o.1, .inl o.2) j := true_and_eq_iff_gt hψ.inj _ o

lemma elim_extend_identity (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (sl : (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F) {g : BinaryVector 𝓛.T} {i : 𝓛.ValuationSubringValuationCondition} {n : 𝓛.MatrixCenterInvariant}
    (hi : p.submoduleGetLeftBind c g i = some n) (li : ¬ i.isLeft) :
    𝓛.elimExtend (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 1)).1) g) sl i = 𝓛.matrixNeNatAbs w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (inr_iff_center_invariant_elim_center_invariant hψ).1 hi
    have h := cond_identity_src_is_left (j 0) fun s => p.matrixSubmoduleSrcIsLeft w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ matrix_submodule_eq_inl hψ j o))
    simp only [MatrixSubmoduleSrcData.elimExtend, comapIffValuation, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (inr_iff_center_invariant hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [limUnderAtTop, Sum.elim_inl, ← ho]
    exact matrix_submodule_eq_inl hψ j o
  · obtain ⟨-, rfl⟩ := inr_iff_elim_center_invariant.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma submodule_elim_src_is_left (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (sl : BinaryVector 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F) {x : BinaryVector 𝓛.T → 𝓛.SubmonoidEndCenterInvariant → F}
    (hx : x = p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 1)).1)) :
    submoduleBoth (fun g (k : 𝓛.ValuationSubringValuationCondition × ((Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ BinaryVector (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.elimExtend (x g) (sl g) k.1)) =
    adjoinEqTop (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matrixNeNatAbs w y n) := by
  subst hx
  rw [submoduleBoth, @inl_identity_exists_cont_continuous Val.aevalEqZeroSValid]
  refine propext_exacts_eq ((iff_statement_eq_proof_type_ne_none_iff (fun i : BinaryVector 𝓛.T × 𝓛.ValuationSubringValuationCondition => p.submoduleGetLeftBind c i.1 i.2) (fun i => i.2.isLeft) 𝓛.encodeBoundMaskedFourVertexModel
    𝓛.injective_in_proof_elim_center_invariant (𝓛.matrixNeNatAbs w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => i_eq_k hp hψ i k) (fun i n => is_left_identity_elim_center_invariant hp hψ i)
    fun i n hi li => elim_extend_identity hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.submoduleGetLeftBind c i.1 i.2 = none <;> simp [comapIffValuation, valuationBoundCharTwoMid, h]
  · simp [comapIffValuation, valuationBoundCharTwoMid, hi]
  · funext k; simp [comapIffValuation, valuationBoundCharTwoMid, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma submodule_src_gt (hp : p.SubringLamCondition) (hψ : p.InjCenterInvariantInjectiveIsLeft) (hγ : ∀ g k, γ g (.inr k) = p.limUnderAtTop w y g k)
    (Φ : (BinaryVector 𝓛.T → 𝓛.TwoNegCondition × 𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame) :
    𝓛.oneLeValuation Φ (p.comapIffValuation c (γ, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 0)).1, (𝓛.toFunSuccAbove c (p.matrixEqAevalSrcIsLeft w 1)).1)) =
      Φ fun g k => p.subInProof w y (g, c, k.1) k.2 := by
  let submoduleSrcIsLeft : BinaryVector 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.matrixNeNatAbs w y) k.2
  have hslImpl : ∀ sl : BinaryVector 𝓛.T → (𝓛.TwoNegCondition × 𝓛.submoduleMatchingTransfer) × BinaryVector (𝓛.l + 1) → F,
      ((∀ g s j, p.valuationBoundCharTwoMid c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.matrixNeNatAbs w y n) ↔ sl = submoduleSrcIsLeft := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [submoduleSrcIsLeft, hs]
      · exact h0 g s j (by simp [valuationBoundCharTwoMid, inl_eq_src, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [submoduleSrcIsLeft, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [submoduleSrcIsLeft, hs]; rfl
      · simp [valuationBoundCharTwoMid, inl_eq_src, hs] at h
  unfold MatrixSubmoduleSrcData.oneLeValuation
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_identity_bool submoduleSrcIsLeft fun sl => Φ fun g k =>
    k.2.elim (p.leCiSupBddAboveRangeLe (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [submodule_elim_src_is_left hp hψ hγ sl rfl, ← mul_assoc, mul_identity_tactic_sign_type, ← propext_exacts_eq (hslImpl sl)]
  rfl
end ShapeKindData

end
end ArithmeticProofFramework.DyadicCycleBound
