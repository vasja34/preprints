-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.EvalEvalBound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

open SubmoduleSystem.Sub ClosedSubmoduleSystem InfAssocFromRowsTheory
universe u

structure SpecializationData (M : FiniteMassSubmoduleSystem.{0} ℚ) (T : ClosedSubmoduleSystem) where
  specialize : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.IsPure (specialize S) ∧ T.localRank (specialize S) = FiniteMassSubmoduleSystem.rank S
  specialize_direct_sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    specialize (S.directSum S' : M.Sub (ι ⊕ κ)) = (specialize S).directSum (specialize S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    specialize (S ⊓ S'.comap (intMatrixCast ℚ t)) = specialize S ⊓ (specialize S').comap t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (specialize S).map t ≤ specialize (S.map (intMatrixCast ℚ t))

theorem exists_atom_map_f (M : FiniteMassSubmoduleSystem.{0} ℚ) (hm : M.mass = 1) (T : ClosedSubmoduleSystem) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsPure (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.localRank (T.pureHull (SubmoduleSystem.Sub.isUnitGtElim v fun i => V (a i))) = FiniteMassSubmoduleSystem.rank (columnSpan v fun i => U (a i))) :
    ∃ b : SpecializationData M T, ∀ a, b.specialize (U a) = V a := by
  obtain ⟨f, atom, hAtomMapF, valEqInf, map_f⟩ := sub_identity_eval_eval_bound gen pure (top.imp fun _ h => h.1) rk
  have mono : ∀ (ι : Type) [Fintype ι], Monotone fun S => (f ι S).1 := fun ι _ _ _ h =>
    Monotone.of_map_inf (valEqInf ι) h
  have map_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => by
    rw [map_f]
    exact s_le_sub_carrier (T.map_mem_C t _ (f _ S).2.1) (mono_identity_le t (f _ S).2.2.1)
  have comap_f : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (B : M.Sub κ),
      (f ι (S ⊓ B.comap (intMatrixCast ℚ t))).1 = (f ι S).1 ⊓ (f κ B).1.comap t := fun {ι κ} _ _ t S B => by
    have hS := (f ι S).2
    have hB := (f κ B).2
    refine (f ι _).2.eq_of_le_of_local_rank_ge (hS.comap_submodule_direct_sum_submodules t hB) (le_inf (mono ι inf_le_left)
      (comap_submodule_iff.1 ((map_le t _).trans (mono κ (comap_submodule_iff.2 inf_le_right))))) (le_of_eq ?_)
    have h₁ := local_rank_nullity (hS.comap_submodule_direct_sum_submodules t hB) t
    have h₂ := local_rank_nullity hS t
    have h₃ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) (S ⊓ B.comap (intMatrixCast ℚ t))
    have h₄ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
    have h₅ : T.localRank (T.pureHull ((f ι S).1.map t)) = FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast ℚ t) : M.Sub κ) := by
      rw [← hAtomMapF, map_f]; rfl
    have h₆ : T.localRank (T.pureHull ((f ι S).1.map t) ⊓ (f κ B).1) = FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast ℚ t) ⊓ B : M.Sub κ) := by
      rw [← hAtomMapF, valEqInf, map_f]; rfl
    rw [map_inf_comap, inf_assoc, ← SubmoduleSystem.Sub.comap_submodule_identity_order_on_submodules, inf_bot_eq] at h₁ h₃
    rw [inr_bound_identity_pos_submodule_equiv_tendsto_locally_data (T.map_mem_C t _ hS.1) (mono_identity_le t hS.2.1) hB.1 hB.2.1, inr_bound_eq_s hB] at h₁
    rw [hAtomMapF] at h₂ ⊢
    linarith
  have hTopIdentityClosedSubPurePureData : ∀ (ι : Type) [Fintype ι], (f ι ⊤).1 = T.o.pow ι := fun ι _ =>
    (f ι ⊤).2.eq_of_le_of_local_rank_ge is_pure_pow_and_rank.1 (f ι ⊤).2.2.1 (by rw [is_pure_pow_and_rank.2, hAtomMapF, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm, mul_one])
  refine ⟨⟨fun {ι} _ => ⟨fun S => (f ι S).1, mono ι⟩, fun S => ⟨(f _ S).2, hAtomMapF _ S⟩, fun {ι κ} _ _ S B => ?_,
    comap_f, map_le⟩, atom⟩
  change (f _ (S.directSum B)).1 = (f ι S).1.directSum (f κ B).1
  rw [direct_sum_submodules_eq_comap, ← top_inf_eq (S.comap _), ← sel_identity_from_rows_from_cols (R := ℚ), ← sel_identity_from_rows_from_cols (R := ℚ), comap_f, comap_f, hTopIdentityClosedSubPurePureData,
    inf_assoc, ← direct_sum_submodules_eq_comap, direct_sum_submodules_identity_rel_bound, inf_eq_right.2 (direct_sum_submodules_bound (f ι S).2.2.1 (f κ B).2.2.1)]

namespace SpecializationData
variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} (b : SpecializationData M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem realize_top (hm : M.mass = 1) : b.specialize (⊤ : M.Sub ι) = T.o.pow ι :=
  (b.pure ⊤).1.eq_of_le_of_local_rank_ge is_pure_pow_and_rank.1 (b.pure ⊤).1.2.1 (by rw [is_pure_pow_and_rank.2, (b.pure ⊤).2, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hm, mul_one])
theorem sub_eq_bot : b.specialize (⊥ : M.Sub ι) = ⊥ :=
  (sub_eq_zero_direct_sum_submodules.1.eq_of_le_of_local_rank_ge (b.pure ⊥).1 bot_le (by rw [sub_eq_zero_direct_sum_submodules.2, (b.pure ⊥).2, FiniteMassSubmoduleSystem.rank_bot])).symm
theorem comap_matrix_eq (S S' : M.Sub ι) : b.specialize (S ⊓ S') = b.specialize S ⊓ b.specialize S' := by
  classical
  simpa only [int_matrix_cast_one, comap_one] using b.comap 1 S S'
private theorem to_linear_map_identity (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.specialize (S.map (intMatrixCast ℚ t)) = T.pureHull ((b.specialize S).map t) := by
  have hS := (b.pure S).1
  refine ((inr_bound_bound (T.map_mem_C t _ hS.1) (mono_identity_le t hS.2.1)).1.eq_of_le_of_local_rank_ge (b.pure _).1
    (pure_hull_le (T.map_mem_C t _ hS.1) (b.pure _).1 (b.map t S)) (le_of_eq ?_)).symm
  have h := local_rank_nullity hS t
  rw [← b.sub_eq_bot, ← b.comap, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S]
theorem specialize_sup (S S' : M.Sub ι) : b.specialize (S ⊔ S') = T.pureHull (b.specialize S ⊔ b.specialize S') := by
  have hS := (b.pure S).1
  have hS' := (b.pure S').1
  have mem := (T.C ι).sup_mem hS.1 hS'.1
  refine ((inr_bound_bound mem (sup_le hS.2.1 hS'.2.1)).1.eq_of_le_of_local_rank_ge (b.pure _).1
    (pure_hull_le mem (b.pure _).1 (b.specialize.mono.le_map_sup S S')) (le_of_eq ?_)).symm
  have h := inr_bound_identity_step_rank_integrals hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [inr_bound_eq_s hS, inr_bound_eq_s hS', inr_bound_eq_s (hS.degree_of_le_n hS'), ← b.comap_matrix_eq, (b.pure _).2, (b.pure _).2, (b.pure _).2] at h
  rw [(b.pure _).2]
  linarith [FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S']
theorem rel_le_enn_real_direct_sum_submodules (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.specialize S) (T.subInProof φ (b.specialize S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  refine ((b.pure S).1.rel_le_enn_real_direct_sum_submodules (b.pure S').1 hφ).trans_eq ?_
  rw [← b.comap_matrix_eq, (b.pure _).2, (b.pure _).2, ← FiniteMassSubmoduleSystem.rel_eq_sub inf_le_left, ENNReal.ofReal_mul hφ,
    ENNReal.ofReal_toReal (FiniteMassSubmoduleSystem.rel_distinct _ _), M.rel_inf]

section Action
variable {Γ : Type} [Group Γ] (a : SubmoduleSystem.Action Γ M.toSubmoduleSystem) (a' : T.Action Γ) (g : Γ)

private theorem app_identity_closed_sub_pure_pure_data (hm : M.mass = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.specialize U) = b.specialize ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) :
    a'.app g (b.specialize S) = b.specialize ((a.hom g).app ι S) := by
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [SubmoduleSystem.Hom.app_eq_bot, b.sub_eq_bot, a'.number_field_eq_one]
  | inf _ _ e e' => rw [SubmoduleSystem.Hom.app_identity, b.comap_matrix_eq, b.comap_matrix_eq, a'.degree_of_le_n g (b.pure _).1.1 (b.pure _).1.1, e, e']
  | @sup _ _ A B _ _ e e' =>
    have hA := (b.pure A).1
    have hB := (b.pure B).1
    rw [SubmoduleSystem.Hom.app_sup, b.specialize_sup, b.specialize_sup,
      a'.pure_hull g ((T.C _).sup_mem hA.1 hB.1) (sup_le hA.2.1 hB.2.1), a'.sup g _ hA.1 _ hB.1, e, e']
  | @map _ _ _ _ t A _ e =>
    have hA := (b.pure A).1
    obtain ⟨c, t, hc, rfl⟩ := exists_integer_matrix_scale t
    rw [smul_mem_map_smul_eq hc, SubmoduleSystem.Hom.app_map, b.to_linear_map_identity, b.to_linear_map_identity,
      a'.pure_hull g (T.map_mem_C t _ hA.1) (mono_identity_le t hA.2.1), a'.map g t _ hA.1, e]
  | @comap _ _ _ _ t B _ e =>
    obtain ⟨c, t, hc, rfl⟩ := exists_integer_matrix_scale t
    rw [comap_smul_of_is_unit hc, SubmoduleSystem.Hom.app_comap, ← top_inf_eq (B.comap _),
      ← top_inf_eq (((a.hom g).app _ B).comap _), b.comap, b.comap, b.realize_top hm,
      a'.inf_comap g t _ h_ss_identity_mem _ (b.pure B).1.1, a'.o, e]
end Action

theorem action_on_specialization (hm : M.mass = 1) {Γ : Type} [Group Γ] (a : SubmoduleSystem.Action Γ M.toSubmoduleSystem)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := M) ((a.hom g).app ι S) = FiniteMassSubmoduleSystem.rank S) (a' : T.Action Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.genClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.specialize U) = b.specialize ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.specialize S) = b.specialize ((a.hom g).app ι S) := by
  let f : M.Sub ι → SubCarrier T ι := fun S => ⟨a'.app g (b.specialize S), (a'.app_identity_closed_submodule_system_action g (b.pure S).1).1⟩
  let f' : M.Sub ι → SubCarrier T ι := fun S => ⟨b.specialize ((a.hom g).app ι S), (b.pure _).1⟩
  have hf : Monotone f := fun A B le => (a'.valuation_iff_comap g (b.pure A).1.1 (b.pure B).1.1).2 (b.specialize.mono le)
  have hf' : Monotone f' := fun A B le => b.specialize.mono ((a.hom g).mono le)
  exact congrArg Subtype.val (RealValuedLattice.le_antisymm_le_of_forall_pos_le_add_eq (s := {B | SubmoduleSystem.GeneratedBy 𝒰 ι B}) (f := f) (g := f')
    (Set.eq_univ_iff_forall.1 (gen ι))
    (RealValuedLattice.rank_distance_map_le hf fun A => (a'.app_identity_closed_submodule_system_action g (b.pure A).1).2.trans (b.pure A).2)
    (RealValuedLattice.rank_distance_map_le hf' fun A => (b.pure _).2.trans (ha g ι A))
    (fun B hB => Subtype.ext (b.app_identity_closed_sub_pure_pure_data a a' g hm (h g) hB)) S)
end SpecializationData

end ArithmeticProofFramework
