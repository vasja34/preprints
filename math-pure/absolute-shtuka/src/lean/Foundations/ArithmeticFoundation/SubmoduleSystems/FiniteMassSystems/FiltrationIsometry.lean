-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N P : FiniteMassSubmoduleSystem.{u} R}
open RadialMetricAction
section repFiltrationIsometry
variable (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
@[simp] theorem cone_eq_app (x : M.F) (a : ℝ) : (mapFiltration φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_cone : Isometry (mapFiltration φ h) := .of_dist_eq (L2Filtration.dist_identity_bounded_step_filtrations _ _ _ φ.app_identity)
theorem cone_identity (x y : M.F) : mapFiltration φ h (x ⊞₂ y) = mapFiltration φ h x ⊞₂ mapFiltration φ h y :=
  L2Filtration.range_step_eq_shift_is_compl _ _ _ φ.app_identity x y
theorem map_filtration_smul (t : ℝ≥0) (x : M.F) : mapFiltration φ h (t • x) = t • mapFiltration φ h x := L2Filtration.lipschitz_with_mk_one_eq _ _ _ t x
theorem cone_eq_zero : mapFiltration φ h 0 = 0 := L2Filtration.value_eq_zero_shift_is_compl _ _ _
theorem matrix_identity_filtration_isometry (x y : M.F) : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := L2Filtration.matrix_identity_l2_filtration _ _ _ φ.app_identity x y
theorem cone_identity_filtration_isometry (x : M.F) : (mapFiltration φ h x).rankMeasure = x.rankMeasure := L2Filtration.step_identity_eq _ _ _ x
theorem cone_identity_finite_mass_systems (A : ℝ≥0) (x : M.F) : mapFiltration φ h (x.truncate A) = (mapFiltration φ h x).truncate A := L2Filtration.step_identity_apply_ite_eq_comp_step _ _ _ A x
theorem cone_in_proof_filtration_isometry {x x' : M.F} (e : L2Filtration.IsOpposite x x') : L2Filtration.IsOpposite (mapFiltration φ h x) (mapFiltration φ h x') :=
  e.isometry_of_dist_eq _ _ _ ((isometry_cone φ h).dist_eq x x')
end repFiltrationIsometry

structure ClosedAppSubAppData (G : Type) [Group G] (M : FiniteMassSubmoduleSystem.{u} R) extends SubmoduleSystem.Action G M.toSubmoduleSystem where
  logLeNatAbs : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((hom g).app ι S) = FiniteMassSubmoduleSystem.rank S
namespace ClosedAppSubAppData
variable {G : Type} [Group G] (a : ClosedAppSubAppData G M)
theorem cone_step (g : G) : SubAppCondition (a.hom g) := a.logLeNatAbs g
def linearMapIff (g : G) (x : M.F) : M.F := mapFiltration (a.hom g) (a.logLeNatAbs g Unit) x
@[simp] theorem step_eq_app (g : G) (x : M.F) (c : ℝ) : (a.linearMapIff g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem x_identity_filtration_isometry (x : M.F) : a.linearMapIff 1 x = x := L2Filtration.ext (funext fun _ => a.one Unit _)
theorem mul_identity_filtration_isometry (g h : G) (x : M.F) : a.linearMapIff (g * h) x = a.linearMapIff g (a.linearMapIff h x) :=
  L2Filtration.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def mulActionInProof : MulAction G M.F where
  smul := a.linearMapIff
  one_smul := a.x_identity_filtration_isometry
  mul_smul := a.mul_identity_filtration_isometry
theorem continuous_continuous_eq (g : G) (x y : M.F) : a.linearMapIff g (x ⊞₂ y) = a.linearMapIff g x ⊞₂ a.linearMapIff g y := cone_identity _ _ x y
theorem value_eq_zero_lipschitz_with (g : G) : a.linearMapIff g 0 = 0 := cone_eq_zero _ _
def comapSubmodule {H : Type} [Group H] (f : H →* G) : ClosedAppSubAppData H M := ⟨a.toAction.comapSubmodule f, fun h => a.logLeNatAbs (f h)⟩
@[simp] theorem comap_submodule_identity_filtration_isometry {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.comapSubmodule f).linearMapIff h x = a.linearMapIff (f h) x := rfl
end ClosedAppSubAppData
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
