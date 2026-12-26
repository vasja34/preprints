module

public import SmithLayers.ProjectionPair
public import SmithLayers.Prepared

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open ArithmeticProofFramework IsLocalRing SmithLayers.Integral SmithLayers.Measure
open scoped Pointwise
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B] [DecidableEq I] [DecidableEq J]
 (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]
 (p : Nat.Primes) (u : Irreducible (p.val : R))

omit [DecidableEq J] [DecidableEq I] [Fintype J] in
theorem rank_null {K : Type} [Field K] (f : (I → K) →ₗ[K] (J → K))
    (S : Submodule K (I → K)) :
    Module.finrank K (S.map f) + Module.finrank K ↥(S ⊓ LinearMap.ker f) =
      Module.finrank K S := by
  have a := LinearMap.finrank_range_add_finrank_ker (f.comp S.subtype)
  rw [(Submodule.equivMapOfInjective S.subtype S.subtype_injective
    (LinearMap.ker _)).finrank_eq,LinearMap.ker_comp,Submodule.map_comap_eq,
    LinearMap.range_comp,Submodule.range_subtype] at a
  exact a

include u

theorem complementary (A : Matrix J I ℤ) (S : Submodule ℚ (I → ℚ))
    (W : Submodule ℚ (J → ℚ)) (a : S.map (linear ℚ A) ≤ W) :
    read R A S + read R (snd J I) (prepared p A S W) = Module.finrank ℚ S := by
  rw [read,read,prepared_kernel R p u _ _ _ a,residueImage,rank_null,reduction_rank R u]

omit [DecidableEq J] [DecidableEq I] in
theorem lipschitz (A : Matrix J I ℤ) (S T : Submodule ℚ (I → ℚ)) :
    Nat.dist (read R A S) (read R A T) ≤
      Module.finrank ℚ ↥(S ⊔ T) - Module.finrank ℚ ↥(S ⊓ T) := by
  let F := linear (ResidueField R) A
  let Q := fun U => red (sp R (I:=I) U)
  have m : Monotone Q := fun _ _ h => Submodule.map_mono (monotone R h)
  have a (U V : Submodule ℚ (I → ℚ)) (e : U ≤ V) : read R A U ≤ read R A V :=
    Submodule.finrank_mono (Submodule.map_mono (m e))
  have g (U : Submodule ℚ (I → ℚ)) :
      read R A U + Module.finrank (ResidueField R) ↥(Q U ⊓ LinearMap.ker F) =
        Module.finrank ℚ U := (rank_null F _).trans (reduction_rank R u U)
  have h := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker F)
    (m (show S ⊓ T ≤ S ⊔ T from inf_le_left.trans le_sup_left)))
  have b := g (S ⊔ T)
  have c := g (S ⊓ T)
  have d := a S (S ⊔ T) le_sup_left
  have e := a T (S ⊔ T) le_sup_right
  have j := a (S ⊓ T) S inf_le_left
  have k := a (S ⊓ T) T inf_le_right
  unfold Nat.dist
  omega

end SmithLayers.Local
