module

public import AbsoluteShtuka.Profiles.Columns

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.MapRelIffMapInfTheory Filter Topology AbsoluteShtuka.Realization
open scoped ENNReal

/-- There is no finiteness hypothesis on the length of this interval. -/
abbrev segment (M : Space) {a b : M.toSubmoduleSystem.Sub Bool} (h : b ≤ a) : Space where
  toMeasuredSubmoduleSystem := MeasuredSubmoduleSystem.subringLinearMap (SubmoduleSystem.sNeMass a b h)
    (fun S T => M.rel (subProductSubmodules S) (subProductSubmodules T)) (submodule_system_gt_rel_finite_mass_systems M.toMeasuredSubmoduleSystem a b h)
  strict e := iff_submodule_iff_sub.mp (M.strict e)
  complete := by
    constructor
    · intro i _ S m f
      obtain ⟨Y,k,d⟩ := M.complete.up (fun n => subProductSubmodules (S n))
        (fun _ _ l => iff_submodule_iff_sub.mpr (m l)) f
      have low : b.mvPolynomialIffEval i ≤ Y := (sub_identity_bot_le_le (S 0)).trans (M.strict (k 0))
      have high : Y ≤ a.mvPolynomialIffEval i :=
        M.strict <| nonpos_iff_eq_zero.mp <| ge_of_tendsto' d fun n => M.rel_bound Y (le_top_sub_identity_le (S n))
      refine ⟨subSNeMass h Y,?_⟩
      change (∀ n, M.rel _ (subProductSubmodules _) = 0) ∧ Tendsto (fun n => M.rel (subProductSubmodules _) _) _ _
      rw [x_identity_product_submodules low high]; exact ⟨k,d⟩
    · intro i _ S m f
      obtain ⟨Y,k,d⟩ := M.complete.down (fun n => subProductSubmodules (S n))
        (fun _ _ l => iff_submodule_iff_sub.mpr (m l)) f
      have high : Y ≤ a.mvPolynomialIffEval i := (M.strict (k 0)).trans (le_top_sub_identity_le (S 0))
      have low : b.mvPolynomialIffEval i ≤ Y :=
        M.strict <| nonpos_iff_eq_zero.mp <| ge_of_tendsto' d fun n => M.rel_bound_enn_real (sub_identity_bot_le_le (S n)) Y
      refine ⟨subSNeMass h Y,?_⟩
      change (∀ n, M.rel (subProductSubmodules _) _ = 0) ∧ Tendsto (fun n => M.rel _ (subProductSubmodules _)) _ _
      rw [x_identity_product_submodules low high]; exact ⟨k,d⟩

structure Window (T : ClosedSubmoduleSystem) (p : Nat.Primes) extends Bound T p where
  V : M.toSubmoduleSystem.Sub Unit
  B : M.toSubmoduleSystem.Sub Unit
  included : B ≤ V

namespace Window
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i j : Type} [Fintype i] [Fintype j]

theorem span : row ⊥ w.B ≤ row w.U w.V := row_le bot_le w.included
abbrev D := segment w.M w.span
abbrev lift (X : w.D.toSubmoduleSystem.Sub i) := subProductSubmodules (hBA:=w.span) X
theorem inject : Function.Injective (w.lift (i:=i)) := fun _ _ e =>
  le_antisymm (iff_submodule_iff_sub.mp e.le) (iff_submodule_iff_sub.mp e.ge)

theorem low (i : Type) [Fintype i] : (row (⊥ : w.M.toSubmoduleSystem.Sub Unit) w.B).mvPolynomialIffEval i =
    cols ⊥ (w.B.pow i) := by rw [rows,Sub.sub_eq_bot_exacts]

theorem bottom : w.lift (⊥ : w.D.toSubmoduleSystem.Sub i) = cols ⊥ (w.B.pow i) :=
  sub_identity_measured_systems.trans (w.low i)

theorem kernel (killed : w.V.map (disc p) ≤ w.B) : w.lift (ker w.D.toSubmoduleSystem p) = cols ⊥ w.V := by
  change subProductSubmodules (hBA:=w.span) (Sub.comap (disc p) ⊥) = _
  erw [comap_submodule_identity_product_submodules,sub_identity_measured_systems,w.low,rows,Sub.n_identity,Sub.n_identity,Sub.n_identity,
    cols_pre,cols_inf,inf_comm _ w.U,w.clean,inf_eq_right.mpr (Sub.comap_submodule_iff.mp killed)]

theorem kernel_value (killed : w.V.map (disc p) ≤ w.B) : w.D.rel (ker w.D.toSubmoduleSystem p) ⊥ = w.M.rel w.V w.B := by
  change w.M.rel (w.lift _) (w.lift _) = _
  rw [w.kernel killed,w.bottom,Sub.n_identity,cols_index,w.M.rel_eq_zero_of_le (le_refl _),zero_add]

#print axioms segment
#print axioms kernel
#print axioms kernel_value
end Window
end AbsoluteShtuka.Profiles
