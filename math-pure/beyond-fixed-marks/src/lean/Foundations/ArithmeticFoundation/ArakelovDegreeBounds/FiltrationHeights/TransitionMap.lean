-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubBound
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.SubInfBotEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def supportLeCard (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem arithmetic_action_identity_sub_order_iso {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : arithmeticAction W (supportLeCard μ t) x (k, m) = arithmeticAction W t (fun i => x (i, m)) k := by
  classical
  simp [supportLeCard, arithmetic_action_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

section FamElimInrDepNilData
variable {M N : SubmoduleSystem.{u} R}
def detEqFromCols (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.pi Y).comap (selImpl R fun p : ι × J => (p.1, (), p.2))

theorem iff_iff_sub_sub {Y : J → M.Sub ι} {x} : x ∈ (detEqFromCols Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  comap_submodule_iff_order_on_submodules.trans submodule_system_iff

theorem monotone_sub_le {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : detEqFromCols Y ≤ detEqFromCols Z := monotone_setoid _ (sub_bound_order_on_submodules h)

theorem sub_gt_transition_map (Y Z : J → M.Sub ι) : detEqFromCols (fun j => Y j ⊓ Z j) = detEqFromCols Y ⊓ detEqFromCols Z := by
  rw [detEqFromCols, sub_identity_det_eq_from_cols, Sub.comap_submodule_identity_order_on_submodules, detEqFromCols, detEqFromCols]

theorem le_antisymm_sup_le_gt (Y Z : J → M.Sub ι) : detEqFromCols (fun j => Y j ⊔ Z j) = detEqFromCols Y ⊔ detEqFromCols Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (monotone_sub_le fun _ => le_sup_left) (monotone_sub_le fun _ => le_sup_right))
  choose a ha b hb e using fun j => add_iff_s_identity.1 (iff_iff_sub_sub.1 hx j)
  exact add_iff_s_identity.2 ⟨fun p => a p.2.2 p.1, iff_iff_sub_sub.2 ha, fun p => b p.2.2 p.1, iff_iff_sub_sub.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem sub_identity_transition_map (U : J → M.Sub Unit) : (Sub.pi U).mvPolynomialIffEval ι = detEqFromCols fun j => (U j).pow ι :=
  a_eq_b fun x => by
    simp only [sub_iff_comap_submodule_eq_direct_sum, iff_iff_sub_sub, aeval_mem_submodule_fix_sub]
    exact (forall_congr' fun _ => Sub.submodule_system_iff).trans forall_comm

theorem comap_submodule_identity_transition_map (t : Matrix κ ι R) (Y : J → M.Sub κ) : detEqFromCols (fun j => (Y j).comap t) =
    (detEqFromCols Y).comap (supportLeCard (Unit × J) t) :=
  a_eq_b fun x => by simp only [iff_iff_sub_sub, Sub.submodule_system_iff_arithmetic_action, arithmetic_action_identity_sub_order_iso]

theorem sub_gt_filtration_heights (t : Matrix κ ι R) (Y : J → M.Sub ι) : detEqFromCols (fun j => (Y j).map t) =
    (detEqFromCols Y).map (supportLeCard (Unit × J) t) := by
  refine a_eq_b fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.spec_iff_top.1 (iff_iff_sub_sub.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, iff_iff_sub_sub.2 hx, funext fun p => ?_⟩
    exact (arithmetic_action_identity_sub_order_iso t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact iff_iff_sub_sub.2 fun j => ⟨_, iff_iff_sub_sub.1 hx j, funext fun k => (arithmetic_action_identity_sub_order_iso t x k ((), j)).symm⟩

theorem app_identity_transition_map (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (detEqFromCols Y) = detEqFromCols fun j => φ.app ι (Y j) := by
  rw [detEqFromCols, φ.app_comap, φ.app_eq_sub, detEqFromCols]

def transitionMapImpl (X : M.Sub (ι × Unit)) : M.Sub ι := X.comap (selImpl R Prod.fst)

theorem transition_map_iff {X : M.Sub (ι × Unit)} {x} : x ∈ (transitionMapImpl X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := comap_submodule_iff_order_on_submodules

theorem transition_map_bound {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : transitionMapImpl X ≤ transitionMapImpl Y := monotone_setoid _ h

theorem transition_map_identity_dep_subalgebra_end_degree_dep_data (X Y : M.Sub (ι × Unit)) : transitionMapImpl (X ⊓ Y) = transitionMapImpl X ⊓ transitionMapImpl Y := Sub.comap_submodule_identity_order_on_submodules _ X Y

theorem transition_map_identity_step_rank_integrals (X Y : M.Sub (ι × Unit)) : transitionMapImpl (X ⊔ Y) = transitionMapImpl X ⊔ transitionMapImpl Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (transition_map_bound le_sup_left) (transition_map_bound le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := add_iff_s_identity.1 (transition_map_iff.1 hx)
  exact add_iff_s_identity.2 ⟨fun i => a (i, ()), transition_map_iff.2 ha, fun i => b (i, ()), transition_map_iff.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem transition_map_identity_transition_map (U : M.Sub Unit) : transitionMapImpl (U.mvPolynomialIffEval ι) = U.pow ι :=
  a_eq_b fun x => by simp only [transition_map_iff, sub_iff_comap_submodule_eq_direct_sum, aeval_mem_submodule_fix_sub]

theorem transition_map_eq_s (S : M.Sub ι) : transitionMapImpl (S.comap (selImpl R fun i => (i, ()))) = S :=
  a_eq_b fun _ => transition_map_iff.trans comap_submodule_iff_order_on_submodules

theorem transition_map_identity_private (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    transitionMapImpl (X.comap (supportLeCard Unit t)) = (transitionMapImpl X).comap t :=
  a_eq_b fun x => by
    rw [transition_map_iff, Sub.submodule_system_iff_arithmetic_action, Sub.submodule_system_iff_arithmetic_action, transition_map_iff]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => arithmetic_action_identity_sub_order_iso t _ p.1 p.2))

theorem transition_map_identity (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    transitionMapImpl (X.map (supportLeCard Unit t)) = (transitionMapImpl X).map t := by
  refine a_eq_b fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.spec_iff_top.1 (transition_map_iff.1 hy)
    exact ⟨fun i => x (i, ()), transition_map_iff.2 hx, funext fun k => (arithmetic_action_identity_sub_order_iso t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact transition_map_iff.2 ⟨_, transition_map_iff.1 hx, funext fun p => arithmetic_action_identity_sub_order_iso t _ p.1 p.2⟩
end FamElimInrDepNilData

section absSubNonpos
open FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R}

theorem equiv_refl_transition_map (Y : J → M.Sub ι) : rank (M := M) (detEqFromCols Y) = ∑ j, rank (Y j) :=
  (comap_submodule_sel ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (submodule_system_eq_sum Y)

theorem tendsto_bound_transition_map (X : M.Sub (ι × Unit)) : rank (M := M) (transitionMapImpl X) = rank X := comap_submodule_sel (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem lift_bound_filtration_heights (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) : B.mvPolynomialIffEval ι ≤ CompleteMeasuredSubmoduleSystem.lift S :=
  CompleteMeasuredSubmoduleSystem.lift_eq_succ.symm.trans_le (CompleteMeasuredSubmoduleSystem.lift_iff.2 bot_le)

theorem lift_bound_transition_map (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) : CompleteMeasuredSubmoduleSystem.lift S ≤ A.mvPolynomialIffEval ι :=
  (CompleteMeasuredSubmoduleSystem.lift_iff.2 le_top).trans_eq CompleteMeasuredSubmoduleSystem.lift_eq_cast_succ

theorem lift_identity (t : Matrix J ι R) (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (S.map t : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub J) = (CompleteMeasuredSubmoduleSystem.lift S).map (supportLeCard κ t) ⊔ B.mvPolynomialIffEval J := CompleteMeasuredSubmoduleSystem.lift_identity t S

theorem lift_identity_s_ne_mass (t : Matrix J ι R) (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub J) :
    CompleteMeasuredSubmoduleSystem.lift (S.comap t : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) = (CompleteMeasuredSubmoduleSystem.lift S).comap (supportLeCard κ t) ⊓ A.mvPolynomialIffEval ι :=
  CompleteMeasuredSubmoduleSystem.lift_identity_s_ne_mass t S

theorem lift_rel_identity_eq (S : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA h).Sub ι) :
    rank S = rank (M := M) (CompleteMeasuredSubmoduleSystem.lift S) - rank (M := M) (B.mvPolynomialIffEval ι) :=
  (CompleteMeasuredSubmoduleSystem.rel_identity_finite_mass_submodule_system_lax_hom S).trans (rel_eq_sub (lift_bound_filtration_heights S))
end absSubNonpos
end AppSubTheory

end ArithmeticProofFramework
