-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.GenClosure
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.AppUltrafilter
import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.LenEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure PreorderMatrixRankBoundElimLamData (R : Type) [CommRing R] (T : Type) [Preorder T] where
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → T) → (ι → T) → Matrix κ ι R → ℝ≥0
  eRkIffIsAlgebraic : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → T) (a : ι → T), rk b a 0 = 0
  rankBoundPreorderMatrixRankBoundElimLamData : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (c : μ → T) (b : κ → T) (a : ι → T)
    (s : Matrix μ κ R) (t : Matrix κ ι R), (∀ m k, s m k ≠ 0 → b k ≤ c m) → (∀ k i, t k i ≠ 0 → a i ≤ b k) →
    rk c a (s * t) ≤ rk c b s ∧ rk c a (s * t) ≤ rk b a t
  hMapPreorderMatrixRankBoundElimLamData : ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b : κ → T) (b' : κ' → T)
    (a : ι → T) (a' : ι' → T) (t : Matrix κ ι R) (t' : Matrix κ' ι' R) (w : Matrix κ ι' R),
    (∀ k i, t k i ≠ 0 → a i ≤ b k) → (∀ k i, t' k i ≠ 0 → a' i ≤ b' k) → (∀ k i, w k i ≠ 0 → a' i ≤ b k) →
    rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = rk b a t + rk b' a' t' ∧
    rk b a t + rk b' a' t' ≤ rk (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
private def PreorderMatrixRankBoundElimLamData.nNRealCoeZero {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : PreorderMatrixRankBoundElimLamData R T) :
    PreorderOrderTopTheory.PreorderMatrixRowFromRowsData R T where
  N a t := r.rk (fun _ => ⊤) a t
  zero a := by rw [r.eRkIffIsAlgebraic, NNReal.coe_zero]
  row a s t := (r.rankBoundPreorderMatrixRankBoundElimLamData _ (fun _ => ⊤) a s t (fun _ _ _ => le_top) fun _ _ _ => le_top).2
  col b a s t h := (r.rankBoundPreorderMatrixRankBoundElimLamData _ b a s t (fun _ _ _ => le_top) h).1
  diag a a' t t' := by
    have h := (r.hMapPreorderMatrixRankBoundElimLamData (fun _ => ⊤) (fun _ => ⊤) a a' t t' 0 (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).1
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h.le
  triImpl a a' t t' w := by
    have h := (r.hMapPreorderMatrixRankBoundElimLamData (fun _ => ⊤) (fun _ => ⊤) a a' t t' w (fun _ _ _ => le_top) (fun _ _ _ => le_top)
      fun _ _ _ => le_top).2
    rw [Sum.elim_lam_const_lam_const] at h
    exact_mod_cast h
theorem PreorderMatrixRankBoundElimLamData.surjective_eq_rel {R T : Type} [CommRing R] [Preorder T] [OrderTop T] (r : PreorderMatrixRankBoundElimLamData R T) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} R) (U : T → M.Sub Unit), Monotone U ∧ U ⊤ = ⊤ ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → T) (t : Matrix κ ι R),
        FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) = r.rk (fun _ => ⊤) a t :=
  r.nNRealCoeZero.surjective_eq_rel

end ArithmeticProofFramework
