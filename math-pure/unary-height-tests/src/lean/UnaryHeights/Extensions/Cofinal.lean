module

public import UnaryHeights.Extensions.Boundary

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Bound
variable (T : ArithmeticProofFramework.ClosedSubmoduleSystem) {i k : Type} [Fintype i] [Fintype k]
abbrev Index := ↥(T.C Unit)
local instance : Nonempty (Index T) := ⟨⟨⊥,T.bot_mem' Unit⟩⟩
def u : Ultrafilter (Index T) := Ultrafilter.of atTop
abbrev layer (D : Index T) := Cut.part T.toMeasuredSubmoduleSystem D.val ⊥ bot_le
abbrev pre := UltrafilterLeNhdsLimTheory.pre (u T) (layer T)
abbrev cap (D : Index T) (X : T.Sub i) : (layer T D).Sub i :=
  Cut.cut (bot_le : (⊥ : T.Sub Unit) ≤ D.val) X
abbrev lift (D : Index T) (X : (layer T D).Sub i) : T.Sub i :=
  Cut.lift (bot_le : (⊥ : T.Sub Unit) ≤ D.val) X

theorem bounded {X : T.Sub i} (hx : X ∈ T.C i) :
    ∀ᶠ D in (u T : Filter (Index T)), X ≤ D.val.pow i := by
  apply Eventually.filter_mono (Ultrafilter.of_le atTop)
  rw [show (fun D : Index T => X ≤ D.val.pow i) =
      (fun D => ∀ j : i, X.map (selImpl ℤ fun _ : Unit => j) ≤ D.val) from by
    funext D
    simp only [pow_eq_enn_real,Finset.le_inf_iff,Finset.mem_univ,forall_const,comap_submodule_iff]]
  apply eventually_all.mpr
  intro j
  exact eventually_ge_atTop (⟨_,T.map_mem_C (selImpl ℤ fun _ : Unit => j) X hx⟩ : Index T)

theorem exact_on {X : T.Sub i} (hx : X ∈ T.C i) :
    ∀ᶠ D in (u T : Filter (Index T)), lift T D (cap T D X) = X := by
  filter_upwards [bounded T hx] with D d
  unfold lift cap
  rw [Cut.round,inf_eq_left.mpr d,sub_eq_bot_exacts,sup_bot_eq]

def pack (X : T.Sub i) : (pre T).Sub i :=
  productSubmodulesSub (M := fun D => (layer T D).toSubmoduleSystem) (fun D => cap T D X)

theorem index {X Y : T.Sub i} (hx : X ∈ T.C i) (hy : Y ∈ T.C i) :
    (pre T).rel (pack T X) (pack T Y) = T.rel X Y := by
  refine tendsto_nhds_unique (UltrafilterLeNhdsLimTheory.tendsto_gt_rel_sym_partial_sups (u T) (layer T)
    (fun D => cap T D X) (fun D => cap T D Y)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [exact_on T hx, exact_on T hy] with D dx dy
  exact (Cut.rel (M:=T.toMeasuredSubmoduleSystem) (bot_le : (⊥ : T.Sub Unit) ≤ D.val)
    (cap T D X) (cap T D Y) |>.trans (congrArg₂ T.rel dx dy)).symm

end Bound
end LocalExtensions
