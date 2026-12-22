module

public import UnaryHeights.Minimality.Assembly
public import Mathlib.RingTheory.Discriminant
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

noncomputable section
namespace MinimalSystems.Products
open RankComparison.Cycle Function
variable {X : Type} (f : X → X) (x : X)

theorem rotation (d : 0 < period f x) : Bijective (next f x) := by
  let _ := Fintype.ofEquiv _ (index f x d)
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_,rfl⟩
  intro t
  obtain ⟨n,rfl⟩ := visits f x t
  cases n with
  | succ n => exact ⟨_,next_day f x n⟩
  | zero =>
    refine ⟨atDay f x (period f x - 1),?_⟩
    rw [next_day,Nat.sub_add_cancel d]
    exact Subtype.ext (isPeriodicPt_minimalPeriod f x)

variable (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (ZMod p) L]
    [CharP L p] [IsAlgClosed L]

-- The columns of the evaluation map give all functions after extending scalars.
theorem split (d : 0 < period f x) [Fintype (RankComparison.Cycle.Orbit f x)] :
    ∃ b : Module.Basis (RankComparison.Cycle.Orbit f x) (ZMod p) (R f x p L),
      ∃ v : Module.Basis (RankComparison.Cycle.Orbit f x) L (RankComparison.Cycle.Orbit f x → L),
        ∀ i a, v i a = eval f x p L a (b i) := by
  classical
  let K := FieldAt f x p
  let e := chart f x p L d
  let b := (Module.finBasis (ZMod p) K).reindex
    ((finCongr (GaloisField.finrank p d.ne')).trans (index f x d))
  let m := Algebra.embeddingsMatrixReindex (ZMod p) L b e
  have h : m.det ≠ 0 := by
    have a := (map_ne_zero_iff (algebraMap (ZMod p) L) (algebraMap (ZMod p) L).injective).mpr
      (Algebra.discr_not_zero_of_basis (ZMod p) b)
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two (ZMod p) L b e] at a
    exact fun z => a (by rw [show _ = (0:L) from z,zero_pow (by decide : 2 ≠ 0)])
  have independent := Matrix.linearIndependent_rows_of_det_ne_zero h
  refine ⟨b.map (model f x p L d).toLinearEquiv,basisOfPiSpaceOfLinearIndependent independent,?_⟩
  intro i a
  rw [coe_basisOfPiSpaceOfLinearIndependent,Module.Basis.map_apply]
  rfl

end MinimalSystems.Products
