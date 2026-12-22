module

public import UnaryHeights.Extensions.Separate

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
namespace Bound
open Filter Topology
variable {T : ArithmeticProofFramework.ClosedSubmoduleSystem} {p : Nat.Primes} (ht : T.SubmoduleSystemSubCondition p.val)
include ht

theorem no_kernel {X : T.Sub Unit} (x : X ∈ T.C Unit) (q : Nat.Primes) :
    X ⊓ (⊥ : T.Sub Unit).comap (scalar q) = ⊥ := by
  let t : ℝ := padicValInt p.val q.val
  have k := T.inf_comap_mem_C (scalar q) X x _ (T.bot_mem' _)
  have nz := Int.natCast_ne_zero.mpr q.2.ne_zero
  apply bot_unique
  apply (monotone_in_proof t k (T.bot_mem' _)).mp
  unfold t
  rw [← ht _ k _ nz,← ht _ (T.bot_mem' _) _ nz]
  exact (comap_submodule_iff.mpr inf_le_right).trans bot_le

theorem no_pre_kernel (q : Nat.Primes) : ker (pre T) q = 0 := by
  have a : (⊥ : (pre T).Sub Unit).comap (scalar q) = ⊥ := by
    let R := fun d => (layer T d).toSubmoduleSystem
    rw [← sub_eq_bot_product_submodules (N:=R),← comap_submodule_identity_measured_systems]
    refine congrArg (productSubmodulesSub (M:=R)) (funext fun D => ?_)
    change (⊥ : (layer T D).Sub Unit).comap (scalar q) = ⊥
    apply Cut.inj (bot_le : (⊥ : T.Sub Unit) ≤ D.val)
    rw [Cut.inverse,Cut.bot,n_identity,n_identity,inf_comm,no_kernel ht D.2 q]
  exact (pre T).rel_eq_zero_of_le a.le

theorem same_index (D : Index T) (h : T.o ≤ D.val) :
    T.rel D.val (D.val.map (scalar p)) = T.rel T.o (T.scale 1 T.o) := by
  have m : T.o ∈ T.C Unit := ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem
  have e : D.val.map (scalar p) = T.scale 1 D.val := by
    unfold scalar
    rw [ht D.val D.2 _ (Int.natCast_ne_zero.mpr p.2.ne_zero),padicValInt.self p.2.one_lt,Nat.cast_one]
  have fin : T.rel D.val T.o ≠ ∞ := by
    simpa only [n_identity] using rel_distinct_range_gt_rel D.2
  have g := T.rel_add ((monotone_in_proof 1 m D.2).mpr h) (T.scale_le 1 zero_le_one _ D.2)
  rw [rel_eq_enn_real 1 D.2 m,T.rel_add ToOrderEmbeddingOfMapLEIffTheory.pow_bound_zero_le_one_le h] at g
  rw [e]
  exact (ENNReal.add_left_inj fin).mp (g.symm.trans (add_comm _ _))

omit ht in
theorem pre_defect (A : ArithmeticGaussianGeometry) (l : Nat.Primes) : defect (pre (place A l)) l = 1 := by
  let V := place A l
  have : Nonempty (Index V) := ⟨⟨V.o,ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem⟩⟩
  let R := fun d => (layer V d).toSubmoduleSystem
  unfold defect
  rw [← sub_eq_top_product_submodules (N:=R),← sub_theore_gt]
  refine tendsto_nhds_unique (UltrafilterLeNhdsLimTheory.tendsto_gt_rel_sym_partial_sups (u V) (layer V) ⊤
    (fun d => (⊤ : (layer V d).Sub Unit).map (scalar l))) (tendsto_const_nhds.congr' ?_)
  apply Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop (⟨V.o,ToOrderEmbeddingOfMapLEIffTheory.submodule_system_sub_mem⟩ : Index V)] with D d
  change 1 = (layer V D).rel (⊤ : (layer V D).Sub Unit)
    ((⊤ : (layer V D).Sub Unit).map (scalar l))
  rw [Cut.rel (M:=V.toMeasuredSubmoduleSystem) (bot_le : (⊥ : V.Sub Unit) ≤ D.val),
    Cut.image,Cut.top,Sub.n_identity,Sub.n_identity,sup_bot_eq]
  exact ((same_index (T:=V) (A.subgroup_equiv_prod l) D d).trans (mass A l)).symm

end Bound
end LocalExtensions
