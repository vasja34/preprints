module

public import UnaryHeights.Minimality.Absolute
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubSubmoduleSystem
public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.SymPartialSups
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.UnitTranslation

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 300000
open MapRelIffMapInfTheory
namespace Cut
abbrev part (M : MeasuredSubmoduleSystem.{0} ℤ) (a b : M.toSubmoduleSystem.Sub Unit) (h : b ≤ a) :=
  MeasuredSubmoduleSystem.subringLinearMap (sNeMass a b h) (fun X Y => M.rel (subProductSubmodules X) (subProductSubmodules Y)) (submodule_system_gt_rel_finite_mass_systems M a b h)

variable {M : SubmoduleSystem.{0} ℤ} {a b : M.Sub Unit} (h : b ≤ a)
  {i k : Type} [Fintype i] [Fintype k]

def lift (X : (sNeMass a b h).Sub i) : M.Sub i := (up i).symm (subProductSubmodules X)
def cut (X : M.Sub i) : (sNeMass a b h).Sub i := subSNeMass h (up i X)

theorem inj : Function.Injective (lift (i:=i) h) := by
  intro X Y e
  have g := (up i).symm.injective e
  exact le_antisymm (iff_submodule_iff_sub.mp g.le) (iff_submodule_iff_sub.mp g.ge)

theorem round (X : M.Sub i) : lift h (cut h X) = X ⊓ a.pow i ⊔ b.pow i :=
  (up i).symm_apply_eq.mpr (order_iso_map_sup_eq h X)

theorem top : lift (i:=i) h ⊤ = a.pow i :=
  (up i).symm_apply_eq.mpr (sub_identity_product_submodules.trans (pow_le_add_sub_order_iso a).symm)

theorem bot : lift (i:=i) h ⊥ = b.pow i :=
  (up i).symm_apply_eq.mpr (sub_identity_measured_systems.trans (pow_le_add_sub_order_iso b).symm)

variable (X Y : (sNeMass a b h).Sub i)
theorem join : lift h (X ⊔ Y) = lift h X ⊔ lift h Y :=
  (congrArg (up i).symm (subtype_submodule_identity_eq_measured_systems X Y)).trans ((up i).symm.map_sup _ _)

theorem meet : lift h (X ⊓ Y) = lift h X ⊓ lift h Y :=
  (congrArg (up i).symm (subtype_submodule_identity_eq_product_submodules X Y)).trans ((up i).symm.map_inf _ _)

theorem image (t : Matrix k i ℤ) :
    lift h (X.map t) = (lift h X).map t ⊔ b.pow k :=
  (up k).symm_apply_eq.mpr <| (matrix_identity_product_submodules t X).trans <| by
    rw [OrderIso.map_sup,map_matrix_identity_sub_order_iso,pow_le_add_sub_order_iso,lift,OrderIso.apply_symm_apply]

theorem inverse (t : Matrix i k ℤ) :
    lift h (X.comap t) = (lift h X).comap t ⊓ a.pow k :=
  (up k).symm_apply_eq.mpr <| (comap_submodule_identity_product_submodules t X).trans <| by
    rw [OrderIso.map_inf,comap_submodule_identity_sub_order_iso,pow_le_add_sub_order_iso,lift,OrderIso.apply_symm_apply]

theorem rel {M : MeasuredSubmoduleSystem.{0} ℤ} {u v : M.toSubmoduleSystem.Sub Unit} (h : v ≤ u)
    (X Y : (sNeMass u v h).Sub i) : (part M u v h).rel X Y = M.rel (lift h X) (lift h Y) := by
  rw [← rel_identity_sub_order_iso M (lift h X) (lift h Y)]
  simp only [lift,OrderIso.apply_symm_apply]

end Cut
end LocalExtensions
