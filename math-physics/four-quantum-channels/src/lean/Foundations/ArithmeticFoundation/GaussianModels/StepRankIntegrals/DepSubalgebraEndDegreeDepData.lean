-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.Lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ToOrderEmbeddingOfMapLEIffTheory

universe u

namespace ClosedSubmoduleSystem

structure DepSubalgebraEndDegreeDepData (T : ClosedSubmoduleSystem) (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  mass : M.mass = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  hMemIntCastSurjectiveAct : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FiniteMassSubmoduleSystem.rank (M := M) (ρ S) = T.localRank S
  hMemDepSubalgebraEndDegreeDepData : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.subInProof 1 S) = ρ S
  hMemStepRankIntegrals : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  matrixIntCastSurjectiveAct : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (intMatrixCast K t)
  matrixDepSubalgebraEndDegreeDepData : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.subInProof 1 S ⊓ (T.subInProof 1 B).comap t) = ρ S ⊓ (ρ B).comap (intMatrixCast K t)
  hBBoundIntCastSurjectiveAct : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.directSum B) = ((ρ S).directSum (ρ B) : M.Sub (ι ⊕ κ))

section hoDepSubalgebraEndDegreeDepData
variable {T : ClosedSubmoduleSystem} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def idealInclusion (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.subInProof 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_identity_dep_subalgebra_end_degree_dep_data (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (idealInclusion l S) = T.subInProof 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.subInProof 1 S)).2 ⟨h_s_mem hS, le_sup_right, matrix_gt_lift ho⟩
  have e : idealInclusion l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def massIdealInclusion (l : Lift T K) : T.DepSubalgebraEndDegreeDepData K where
  M := l.M
  mass := l.mass_eq
  ρ := idealInclusion l
  surj B := ⟨l.above B, l.z_mod_iff B, l.above_bound B,
    l.above.injective ((above_identity_dep_subalgebra_end_degree_dep_data l (l.z_mod_iff B) (l.above_bound B)).trans (s_identity_lift (l.low_bound B)))⟩
  hMemIntCastSurjectiveAct S hS ho := by rw [l.logLeNatAbs, above_identity_dep_subalgebra_end_degree_dep_data l hS ho, localRank, subInProof, T.rel_identity, localRank]
  hMemDepSubalgebraEndDegreeDepData S hS ho := l.above.injective <| by
    rw [above_identity_dep_subalgebra_end_degree_dep_data l (h_s_mem hS) (matrix_gt_lift ho), above_identity_dep_subalgebra_end_degree_dep_data l hS ho]
    exact s_identity_lift le_sup_right
  hMemStepRankIntegrals {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_identity_dep_subalgebra_end_degree_dep_data l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.above_identity, above_identity_dep_subalgebra_end_degree_dep_data l hS ho, above_identity_dep_subalgebra_end_degree_dep_data l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrixIntCastSurjectiveAct t S hS ho := l.above.injective <| by
    rw [above_identity_dep_subalgebra_end_degree_dep_data l (T.map_mem_C t S hS) (mono_identity_le t ho), l.map, above_identity_dep_subalgebra_end_degree_dep_data l hS ho, subInProof, subInProof, SubmoduleSystem.Sub.sub_direct_sum_submodules,
      sup_assoc, sup_eq_right.2 (low_bound_lift t)]
  matrixDepSubalgebraEndDegreeDepData t S hS ho B hB ho' := l.above.injective <| by
    rw [above_identity_dep_subalgebra_end_degree_dep_data l (T.inf_comap_mem_C t _ (h_s_mem hS) _ (h_s_mem hB)) (inf_le_of_left_le (matrix_gt_lift ho)), l.above_identity_icc_sub,
      l.comap, above_identity_dep_subalgebra_end_degree_dep_data l hS ho, above_identity_dep_subalgebra_end_degree_dep_data l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (matrix_gt_lift ho))]
    exact s_identity_lift (le_inf le_sup_right (SubmoduleSystem.Sub.comap_submodule_iff.1 ((low_bound_lift t).trans le_sup_right)))
  hBBoundIntCastSurjectiveAct S hS ho B hB ho' := l.above.injective <| by
    rw [above_identity_dep_subalgebra_end_degree_dep_data l (T.directSum_mem_C S hS B hB) (direct_sum_submodules_bound_lift ho ho'), l.above_identity_lift, above_identity_dep_subalgebra_end_degree_dep_data l hS ho,
      above_identity_dep_subalgebra_end_degree_dep_data l hB ho', subInProof, subInProof, subInProof, SubmoduleSystem.Sub.direct_sum_submodules_identity_measured_systems, ← low_identity_finite_mass_systems]
end hoDepSubalgebraEndDegreeDepData

theorem closed_prime (T : ClosedSubmoduleSystem) (h : T.SubmoduleSystemSubConditionClosedSubmoduleSystem) : Nonempty (T.DepSubalgebraEndDegreeDepData ℚ) :=
  (lift_in_proof_lift h).map massIdealInclusion
theorem z_mod_dep_subalgebra_end_degree_dep_data (T : ClosedSubmoduleSystem) (P : ℕ) [Fact P.Prime] (h : T.SubmoduleSystemSubCondition P) :
    Nonempty (T.DepSubalgebraEndDegreeDepData (ZMod P)) := (lift_z_mod P h).map massIdealInclusion

namespace DepSubalgebraEndDegreeDepData
variable {T : ClosedSubmoduleSystem} {K : Type} [Field K] (r : T.DepSubalgebraEndDegreeDepData K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem top_identity_dep_subalgebra_end_degree_dep_data : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem rel_identity_dep_subalgebra_end_degree_dep_data {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.subInProof 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.subInProof 1 S') + T.rel S' (low T ι) := by
    rw [← T.rel_identity, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.rel_identity, T.rel_identity, subInProof]
  have fin : T.rel S (T.subInProof 1 S') ≠ ∞ := ne_top_of_le_ne_top (rel_distinct_lift ho) (T.rel_bound S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.rel_distinct _ _) fin, ← r.M.rel_identity,
    FiniteMassSubmoduleSystem.rel_eq_sub le_sup_right, ← r.hMemStepRankIntegrals S hS ho S' hS' ho', r.hMemIntCastSurjectiveAct _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.hMemIntCastSurjectiveAct _ hS' ho', localRank, localRank, add, ENNReal.toReal_add fin (rel_distinct_lift ho'), add_sub_cancel_right]
private theorem sub_eq_bot_dep_subalgebra_end_degree_dep_data : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.matrixIntCastSurjectiveAct (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem submodule_system_identity_dep_subalgebra_end_degree_dep_data (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SubmoduleSystem.Sub.isUnitGtElim v V) = SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => SubmoduleSystem.Sub.columnImage (fun j => intMatrixCast K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.sub_eq_bot_dep_subalgebra_end_degree_dep_data⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.map_mem_C (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := mono_identity_le (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.hMemStepRankIntegrals _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.matrixIntCastSurjectiveAct _ _ (h i).1 (h i).2))⟩

private theorem iff_strict_rel_identity {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.subInProof 1 S' :=
  ⟨fun h => T.strict ((r.rel_identity_dep_subalgebra_end_degree_dep_data hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h)),
    fun h => (r.ρ.monotone h).trans (r.hMemDepSubalgebraEndDegreeDepData S' hS' ho').le⟩

section Action
variable {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S S' : T.Sub ι}

private theorem app_bound_step_rank_integrals (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.valuation_iff_comap g hS h_ss_identity_mem).2 ho).trans (a.o g ι).le
private theorem app_eq_low : a.app g (low T ι) = low T ι := by rw [a.scale g 1 _ h_ss_identity_mem, a.o]
private theorem app_identity_dep_subalgebra_end_degree_dep_data (hS : S ∈ T.C ι) : a.app g (T.subInProof 1 S) = T.subInProof 1 (a.app g S) := by
  rw [subInProof, a.sup g S hS _ low_membership, app_eq_low, subInProof]
private theorem app_identity_step_rank_integrals (hS : S ∈ T.C ι) : T.localRank (a.app g S) = T.localRank S := by
  rw [localRank, localRank, ← a.rel g S hS _ low_membership, app_eq_low]

private theorem app_bound_dep_subalgebra_end_degree_dep_data (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.iff_strict_rel_identity (a.mem g S hS) (app_bound_step_rank_integrals a g hS ho) (a.mem g S' hS') (app_bound_step_rank_integrals a g hS' ho'), ← app_identity_dep_subalgebra_end_degree_dep_data a g hS',
    a.valuation_iff_comap g hS (h_s_mem hS')]
  exact (r.iff_strict_rel_identity hS ho hS' ho').1 h

private def transitionMapImpl (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem transition_map_eq_app (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.transitionMapImpl a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.app_bound_dep_subalgebra_end_degree_dep_data a g hS' ho' hS ho e.le) (r.app_bound_dep_subalgebra_end_degree_dep_data a g hS ho hS' ho' e.ge)

private theorem adjoin_eq_top_dep_subalgebra_end_degree_dep_data : r.transitionMapImpl a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.top_identity_dep_subalgebra_end_degree_dep_data, r.transition_map_eq_app a g h_ss_identity_mem le_rfl, a.o]
private theorem transition_map_eq_bot : r.transitionMapImpl a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.sub_eq_bot_dep_subalgebra_end_degree_dep_data, r.transition_map_eq_app a g (T.bot_mem' ι) bot_le, a.number_field_eq_one]
private theorem transition_map_identity_step_rank_integrals (X Y : r.M.Sub ι) : r.transitionMapImpl a g (X ⊔ Y) = r.transitionMapImpl a g X ⊔ r.transitionMapImpl a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.hMemStepRankIntegrals S hS ho S' hS' ho', r.transition_map_eq_app a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.transition_map_eq_app a g hS ho,
    r.transition_map_eq_app a g hS' ho', a.sup g S hS S' hS',
    r.hMemStepRankIntegrals _ (a.mem g S hS) (app_bound_step_rank_integrals a g hS ho) _ (a.mem g S' hS') (app_bound_step_rank_integrals a g hS' ho')]
private theorem transition_map_identity (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.transitionMapImpl a g (X.map (intMatrixCast K t)) = (r.transitionMapImpl a g X).map (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrixIntCastSurjectiveAct t S hS ho, r.transition_map_eq_app a g (T.map_mem_C t S hS) (mono_identity_le t ho), r.transition_map_eq_app a g hS ho, a.map g t S hS,
    r.matrixIntCastSurjectiveAct t _ (a.mem g S hS) (app_bound_step_rank_integrals a g hS ho)]
private theorem transition_map_identity_matrix (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.transitionMapImpl a g (X ⊓ Y.comap (intMatrixCast K t)) = r.transitionMapImpl a g X ⊓ (r.transitionMapImpl a g Y).comap (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.matrixDepSubalgebraEndDegreeDepData t S hS ho B hB ho',
    r.transition_map_eq_app a g (T.inf_comap_mem_C t _ (h_s_mem hS) _ (h_s_mem hB)) (inf_le_of_left_le (matrix_gt_lift ho)), r.transition_map_eq_app a g hS ho,
    r.transition_map_eq_app a g hB ho', a.inf_comap g t _ (h_s_mem hS) _ (h_s_mem hB), app_identity_dep_subalgebra_end_degree_dep_data a g hS, app_identity_dep_subalgebra_end_degree_dep_data a g hB,
    r.matrixDepSubalgebraEndDegreeDepData t _ (a.mem g S hS) (app_bound_step_rank_integrals a g hS ho) _ (a.mem g B hB) (app_bound_step_rank_integrals a g hB ho')]
private theorem transition_map_identity_dep_subalgebra_end_degree_dep_data (X Y : r.M.Sub ι) : r.transitionMapImpl a g (X ⊓ Y) = r.transitionMapImpl a g X ⊓ r.transitionMapImpl a g Y := by
  classical
  simpa using r.transition_map_identity_matrix a g (1 : Matrix ι ι ℤ) X Y
private theorem transition_map_identity_private (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.transitionMapImpl a g (Y.comap (intMatrixCast K t)) = (r.transitionMapImpl a g Y).comap (intMatrixCast K t) := by
  simpa only [top_inf_eq, adjoin_eq_top_dep_subalgebra_end_degree_dep_data] using r.transition_map_identity_matrix a g t ⊤ Y
end Action

theorem sub_eq_app (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.Action Γ) :
    ∃ b : SubmoduleSystem.Action Γ r.M.toSubmoduleSystem,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FiniteMassSubmoduleSystem.rank (M := r.M) ((b.hom g).app ι B) = FiniteMassSubmoduleSystem.rank B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', intMatrixCast K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.transitionMapImpl a g, r.transition_map_identity_step_rank_integrals a g⟩, r.transition_map_identity_dep_subalgebra_end_degree_dep_data a g⟩, r.adjoin_eq_top_dep_subalgebra_end_degree_dep_data a g, r.transition_map_eq_bot a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.transition_map_eq_app a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.transition_map_identity a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.transition_map_identity_private a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.transition_map_eq_app a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.transitionMapImpl a (g * h) _ = r.transitionMapImpl a g (r.transitionMapImpl a h _)
    rw [r.transition_map_eq_app a _ hS ho, r.transition_map_eq_app a h hS ho, r.transition_map_eq_app a g (a.mem h S hS) (app_bound_step_rank_integrals a h hS ho), a.mul g h S hS]
  · change FiniteMassSubmoduleSystem.rank (r.transitionMapImpl a g _) = _
    rw [r.transition_map_eq_app a g hS ho, r.hMemIntCastSurjectiveAct _ (a.mem g S hS) (app_bound_step_rank_integrals a g hS ho), r.hMemIntCastSurjectiveAct S hS ho, app_identity_step_rank_integrals a g hS]
end DepSubalgebraEndDegreeDepData
end ClosedSubmoduleSystem

end ArithmeticProofFramework
