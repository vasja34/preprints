-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

structure PreorderMonotoneMonotoneShiftData (T : Type) [Preorder T] where
  o : T
  sh : ℝ → T → T
  monotoneShiftPreorder : ∀ ϑ, Monotone (sh ϑ)
  addBoundIsomRelIdentity : ∀ ϑ sumSubtypeAddSumSubtype l, sh sumSubtypeAddSumSubtype (sh ϑ l) ≤ sh (ϑ + sumSubtypeAddSumSubtype) l ∧ sh (ϑ + sumSubtypeAddSumSubtype) l ≤ sh sumSubtypeAddSumSubtype (sh ϑ l)
  l_bound : ∀ l, sh 0 l ≤ l
  lBoundIsomRelIdentity : ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r : ℝ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  value_eq_zero_aeval_iff_monotone : ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) l, r φ v l = 0
  matrix_eq_card_aeval_iff_monotone : ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l + Fintype.card ρ * (φ' - φ)
  sub_identity_aeval_iff_monotone : ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) l,
    r (φ - ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  matrix_eq_add_aeval_iff_monotone : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (v' : Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l + r φ v' l'
  mul_bound_in_proof_step_rank_integrals : ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) l (q : Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v * q) l' ≤ r φ v l
  mul_bound_in_proof_aeval_iff_monotone : ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) l,
    r φ (p * v) l ≤ r φ v l
  add_le_matrix_aeval_iff_monotone : ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ) l
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) l',
    r φ v l + r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendsto_gt_at_bot : ∀ l, Tendsto (fun φ => r φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0)

def LatticeSystem.subShiftPreorder {R : Type} [CommRing R] (N : LatticeSystem.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.toSubmoduleSystem.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.pow_mem ι⟩).1
structure LatticeSystem.LamInProof {R : Type} [CommRing R] (N : LatticeSystem.{u} R) : Prop where
  chain : ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A : N.L ι), A ≤ N.shift s ι A
  tails : ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ : ℝ => N.rel A (N.subShiftPreorder (-φ) ι) + N.rel (N.subShiftPreorder φ ι) A) atTop (𝓝 0)

structure LatticeSystem.SubsemiringDep {R : Type} [CommRing R] (N N' : LatticeSystem.{u} R) where
  e : ∀ (ι : Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel : ∀ ι [Fintype ι] (A B : N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o : ∀ ι [Fintype ι], e ι ⟨_, N.pow_mem ι⟩ = ⟨_, N'.pow_mem ι⟩
  shift : ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (h : A.1.map t ∈ N.L κ), ValuationSubringFintyCondition t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  comap_submodule_direct_sum_submodules : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.L ι) (B : N.L κ),
    (e ι ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.comap t
  specialize_direct_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : N.L ι) (B : N.L κ),
    (e (ι ⊕ κ) ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.directSum (e κ B).1

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

structure SubMonoMonotoneShiftData where
  N : CompleteMeasuredSubmoduleSystem.{0} ℤ
  U : T → N.toSubmoduleSystem.Sub Unit
  mono : Monotone U
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.rel (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)

structure LamSubMonoShiftData where
  N : LatticeSystem.{0} ℤ
  pow_dvd_ideal : N.LamInProof
  U : T → N.toSubmoduleSystem.Sub Unit
  mono : Monotone U
  unitInProof : ∀ φ, U (τ.sh (-φ) τ.o) = N.subShiftPreorder φ Unit
  gen : N.GeneralPositionImpl fun p : T × ℝ => U p.1 ⊔ N.subShiftPreorder p.2 Unit
  shift : ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.subShiftPreorder (φ - ϑ) Unit
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v (fun i => U (l i)) ⊔ N.subShiftPreorder φ ρ) = τ.r φ v l - Fintype.card ρ * φ

structure Real where
  C : ClosedSubmoduleSystem
  U : T → C.Sub Unit
  mem : ∀ l, U l ∈ C.C Unit
  mono : Monotone U
  unitInProof : U τ.o = C.o
  hEqSubEqApp : ∀ ϑ l, U (τ.sh ϑ l) = C.scale (-ϑ) (U l)
  gen : C.toLatticeSystem.GeneralPositionImpl fun p : T × ℝ => C.subInProof p.2 (U p.1)
  value : ∀ φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
    C.toLatticeSystem.logIndex (C.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (l i))) = τ.r φ v l - Fintype.card ρ * φ

end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
