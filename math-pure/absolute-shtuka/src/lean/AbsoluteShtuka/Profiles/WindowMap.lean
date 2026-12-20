module

public import AbsoluteShtuka.Profiles.IntervalSpace

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Profiles.Window
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.MapRelIffMapInfTheory ArithmeticProofFramework.ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {p : Nat.Primes} (w : Window T p) {i j : Type} [Fintype i] [Fintype j]

def app (X : T.Sub i) : w.D.toSubmoduleSystem.Sub i :=
  subSNeMass w.span (cols (w.d.app i X) (w.B.pow i))

variable {X Y : T.Sub i} {Z : T.Sub j}
theorem show_app (x : X ∈ T.C i) :
    subProductSubmodules (hBA:=w.span) (w.app X) = cols (w.d.app i X) (w.B.pow i) := by
  apply x_identity_product_submodules
  · rw [w.low]; exact cols_le bot_le le_rfl
  · rw [rows]; exact cols_le (w.covers X x) (Sub.span_bound_left w.included)

theorem index (x : X ∈ T.C i) (y : Y ∈ T.C i) :
    w.D.rel (w.app X) (w.app Y) = T.rel X Y := by
  change w.M.rel (w.lift (w.app X)) (w.lift (w.app Y)) = _
  unfold lift
  rw [w.show_app x,w.show_app y,cols_index,w.M.rel_eq_zero_of_le le_rfl,add_zero,w.iso]

theorem order (x : X ∈ T.C i) (y : Y ∈ T.C i) :
    w.app X ≤ w.app Y ↔ X ≤ Y :=
  ⟨fun h => T.strict ((w.index x y).symm.trans (w.D.rel_eq_zero_of_le h)),
    fun h => w.D.strict ((w.index x y).trans (T.rel_eq_zero_of_le h))⟩

theorem faithful (x : X ∈ T.C i) (y : Y ∈ T.C i) (e : w.app X = w.app Y) : X = Y :=
  le_antisymm ((w.order x y).mp e.le) ((w.order y x).mp e.ge)

theorem zero : w.app (⊥ : T.Sub i) = ⊥ := by
  apply w.inject
  rw [w.bottom]; unfold lift; rw [w.show_app (T.bot_mem' i),w.d.app_eq_bot]

theorem meet (x : X ∈ T.C i) (y : Y ∈ T.C i) : w.app (X ⊓ Y) = w.app X ⊓ w.app Y := by
  apply w.inject
  unfold lift
  erw [w.show_app ((T.C i).inf_mem x y),subtype_submodule_identity_eq_product_submodules,w.show_app x,w.show_app y,cols_inf,
    inf_idem,w.d.app_identity]

theorem join (x : X ∈ T.C i) (y : Y ∈ T.C i) : w.app (X ⊔ Y) = w.app X ⊔ w.app Y := by
  apply w.inject
  unfold lift
  erw [w.show_app ((T.C i).sup_mem x y),subtype_submodule_identity_eq_measured_systems,w.show_app x,w.show_app y,cols_sup,
    sup_idem,w.d.app_sup]

theorem image (t : Matrix j i ℤ) (x : X ∈ T.C i) : w.app (X.map t) = (w.app X).map t := by
  apply w.inject
  unfold lift
  erw [w.show_app (T.map_mem_C t _ x),matrix_identity_product_submodules,w.show_app x,w.low,cols_map,cols_sup,
    sup_bot_eq,sup_eq_right.mpr (Sub.arithmetic_action_sum_mem_le t w.B),w.d.app_map]

theorem pull (t : Matrix j i ℤ) (x : X ∈ T.C i) (z : Z ∈ T.C j) :
    w.app (X ⊓ Z.comap t) = w.app X ⊓ (w.app Z).comap t := by
  apply w.inject
  unfold lift
  erw [w.show_app (T.inf_comap_mem_C t _ x _ z),subtype_submodule_identity_eq_product_submodules,comap_submodule_identity_product_submodules,w.show_app x,w.show_app z,
    rows,cols_pre,← inf_assoc,cols_inf,cols_inf,w.d.app_identity,w.d.app_comap,
    inf_eq_left.mpr ((inf_le_left).trans (w.covers _ x)),
    inf_eq_left.mpr (Sub.comap_submodule_iff.mp (Sub.arithmetic_action_sum_mem_le t w.B)),
    inf_eq_left.mpr (Sub.span_bound_left w.included)]

theorem direct (x : X ∈ T.C i) (z : Z ∈ T.C j) :
    w.app (X.directSum Z) = (w.app X).directSum (w.app Z) := by
  apply w.inject
  apply Sub.ext
  intro v
  unfold lift
  erw [w.show_app (T.directSum_mem_C _ x _ z),direct_sum_submodules_iff_inl_sub_order_iso,w.show_app x,w.show_app z,
    w.d.app_direct_sum,direct_sum_submodules_identity_rel_bound,columns,columns,columns,Sub.direct_sum_submodules_iff_inl,Sub.direct_sum_submodules_iff_inl]
  exact and_and_and_comm

theorem power (X : T.Sub Unit) (h : X ∈ T.C Unit) (i : Type) [Fintype i] :
    w.app (X.pow i) = (w.app X).pow i := by
  apply w.inject
  apply Sub.ext
  intro v
  have hmem : v ∈ (w.lift ((w.app X).pow i)).val ↔
      ∀ a : i,
      (fun k : Unit × Bool => v (a,k.2)) ∈ (w.lift (w.app X)).val := by
    constructor
    · intro z a; exact ⟨fun _ => z.1 a,Sub.aeval_mem_submodule_fix_sub.mp z.2 a⟩
    · intro z; exact ⟨fun a => (z a).1 (),Sub.aeval_mem_submodule_fix_sub.mpr fun a => (z a).2⟩
  rw [hmem]; unfold lift; rw [w.show_app (ClosedSubmoduleSystem.comap_linear_map h),w.show_app h,w.d.app_identity_measured_systems]
  simp only [columns,Sub.aeval_mem_submodule_fix_sub,Sub.n_identity,forall_and]

#print axioms index
#print axioms image
#print axioms pull
#print axioms direct
#print axioms power
end AbsoluteShtuka.Profiles.Window
