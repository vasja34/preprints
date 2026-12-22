module

public import UnaryHeights.Extensions.Frame

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
structure InsertAt (M : MeasuredSubmoduleSystem.{0} ℤ) (N : CompleteMeasuredSubmoduleSystem.{0} ℤ) where
  j : ∀ {i : Type} [Fintype i], M.Sub i → N.Sub i
  zero : ∀ i [Fintype i], j (⊥ : M.Sub i) = ⊥
  add : ∀ {i} [Fintype i] (X Y : M.Sub i), j (X ⊔ Y) = j X ⊔ j Y
  image : ∀ {i k} [Fintype i] [Fintype k] (t : Matrix k i ℤ) (X : M.Sub i),
    j (X.map t) = (j X).map t
  pull : ∀ {i k} [Fintype i] [Fintype k] (t : Matrix k i ℤ) (X : M.Sub i) (Y : M.Sub k),
    j (X ⊓ Y.comap t) = j X ⊓ (j Y).comap t
  rel : ∀ {i} [Fintype i] (X Y : M.Sub i), N.rel (j X) (j Y) = M.rel X Y

namespace Bound
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {N : CompleteMeasuredSubmoduleSystem.{0} ℤ} (f : InsertAt (pre T) N)
  {i k : Type} [Fintype i] [Fintype k]
abbrev gather (T : ArithmeticProofFramework.ClosedSubmoduleSystem) (X : ∀ d, (layer T d).Sub i) :=
  productSubmodulesSub (M:=fun d => (layer T d).toSubmoduleSystem) X

theorem le {X Y : ∀ d, (layer T d).Sub i} (e : ∀ᶠ d in (u T : Filter (Index T)), X d = Y d) :
    f.j (gather T X) ≤ f.j (gather T Y) := by
  apply N.strict
  rw [f.rel]
  refine tendsto_nhds_unique (UltrafilterLeNhdsLimTheory.tendsto_gt_rel_sym_partial_sups (u T) (layer T) X Y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [e] with d de
  exact ((layer T d).rel_eq_zero_of_le de.le).symm

theorem agree {X Y : ∀ d, (layer T d).Sub i}
    (e : ∀ᶠ d in (u T : Filter (Index T)), lift T d (X d) = lift T d (Y d)) :
    f.j (gather T X) = f.j (gather T Y) := by
  have eq : ∀ᶠ d in (u T : Filter (Index T)), X d = Y d :=
    e.mono fun d h => Cut.inj (bot_le : (⊥ : T.Sub Unit) ≤ d.val) h
  exact le_antisymm (le f eq) (le f (eq.mono fun _ h => h.symm))

def frame : Frame T N where
  j X := f.j (pack T X)
  zero := by
    intro i _
    rw [← f.zero]
    unfold pack
    rw [← sub_eq_bot_product_submodules (N := fun d => (layer T d).toSubmoduleSystem)]
    apply agree f
    filter_upwards [exact_on T (T.bot_mem' i)] with D h
    rw [h]
    exact ((Cut.bot (i:=i) (bot_le : (⊥ : T.Sub Unit) ≤ D.val)).trans sub_eq_bot_exacts).symm
  add := by
    intro i _ X Y x y
    rw [← f.add]
    unfold pack
    rw [← map_sup_sub_eq]
    apply agree f
    filter_upwards [exact_on T x,exact_on T y,exact_on T ((T.C i).sup_mem x y)] with D a b c
    rw [c]
    exact ((Cut.join (bot_le : (⊥ : T.Sub Unit) ≤ D.val) (cap T D X) (cap T D Y)).trans
      (congrArg₂ (· ⊔ ·) a b)).symm
  image := by
    intro i k _ _ t X x
    rw [← f.image]
    unfold pack
    rw [← sub_theore_gt]
    apply agree f
    filter_upwards [exact_on T x,exact_on T (T.map_mem_C t X x)] with D a b
    rw [b]
    unfold lift at *
    rw [Cut.image,a,sub_eq_bot_exacts,sup_bot_eq]
  pull := by
    intro i k _ _ t X Y x y
    rw [← f.pull]
    unfold pack
    rw [← comap_submodule_identity_measured_systems,← map_inf_sub_eq]
    apply agree f
    filter_upwards [exact_on T x,exact_on T y,exact_on T (T.inf_comap_mem_C t X x Y y),
      bounded T x] with D a b c d
    rw [c,Pi.inf_apply]
    unfold lift at *
    rw [Cut.meet,Cut.inverse,a,b,← inf_assoc,inf_eq_left.mpr (inf_le_left.trans d)]
  rel x y := (f.rel _ _).trans (index T x y)

end Bound
end LocalExtensions
