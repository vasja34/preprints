-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.AddEqMatrix
import ArithmeticFoundation.MetricUltralimits.QuotientAndGradedSystems.Top
import ArithmeticFoundation.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.IsFiniteMeasureIntegrableMapMeasure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure MeasurableSpaceMeasureFinCellData (Ω : Type*) [MeasurableSpace Ω] (L : Type*) [CompleteRankLattice L] where
  ν : Measure Ω
  fin : IsFiniteMeasure ν
  cell : Set Ω → L
  hCellEqTop : cell Set.univ = ⊤
  hCellIdentity : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  hCellIdentityComapSubmodule : ∀ E F, MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  hCellEqReal : ∀ E, MeasurableSet E → val (cell E) = ν.real E
attribute [instance] MeasurableSpaceMeasureFinCellData.fin
namespace MeasurableSpaceMeasureFinCellData
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [CompleteRankLattice L] (C : MeasurableSpaceMeasureFinCellData Ω L)
open RadialMetricAction L2Filtration
theorem cell_eq_bot : C.cell ∅ = ⊥ := CompleteRankLattice.a_eq_bot (by rw [C.hCellEqReal _ .empty]; simp)
theorem cell_bound {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ≤ᵐ[C.ν] F) :
    C.cell E ≤ C.cell F := by
  refine RealValuedLattice.a_le_b (sub_nonpos.2 ?_)
  rw [← C.hCellIdentity E F hE hF, C.hCellEqReal E hE, C.hCellEqReal _ (hE.inter hF)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hE using ⟨hE, hω hE⟩
private theorem cell_bound_comap_submodule {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_bound hE hF (.of_forall fun _ hx => h hx)
private theorem cell_identity_comap_submodule {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E =ᵐ[C.ν] F) :
    C.cell E = C.cell F := by
    apply le_antisymm
    · apply C.cell_bound hE hF
      filter_upwards [h] with ω hw using hw.mp
    · apply C.cell_bound hF hE
      filter_upwards [h] with ω hw using hw.mpr
private theorem matrix_eq_range : totalRank L = C.ν.real Set.univ := by rw [totalRank, ← C.hCellEqTop, C.hCellEqReal _ .univ]
private theorem disjoint_cell {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : Disjoint E F) :
    Disjoint (C.cell E) (C.cell F) := by
  rw [disjoint_iff, ← C.hCellIdentity E F hE hF, h.inter_eq, C.cell_eq_bot]
theorem is_compl_cell {E : Set Ω} (hE : MeasurableSet E) : IsCompl (C.cell E) (C.cell Eᶜ) :=
  ⟨C.disjoint_cell hE hE.compl disjoint_compl_right,
    by rw [codisjoint_iff, ← C.hCellIdentityComapSubmodule _ _ hE hE.compl, Set.union_compl_self, C.hCellEqTop]⟩
theorem cell_identity_good_rule_towers {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋃ n, E n) = ⨆ n, C.cell (E n) := by
  have measurableGtENNReal : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, C.cell (Set.accumulate E n) ≤ ⨆ n, C.cell (E n) := fun n => by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact le_iSup (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.accumulate_succ, C.hCellIdentityComapSubmodule _ _ (measurableGtENNReal n) (hE _)]
      exact sup_le ih (le_iSup (fun n => C.cell (E n)) _)
  refine (RealValuedLattice.a_eq_b_directed_partial_sups (iSup_le fun n => C.cell_bound_comap_submodule (hE n) (.iUnion hE) (Set.subset_iUnion E n))
    ?_).symm
  rw [C.hCellEqReal _ (.iUnion hE)]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate)
    fun n => ?_
  exact (C.hCellEqReal _ (measurableGtENNReal n)).ge.trans (RealValuedLattice.strict_monotone_le (finite n))
theorem cell_identity {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) : C.cell (⋂ n, E n) = ⨅ n, C.cell (E n) := by
  have measurableGtENNReal : ∀ n, MeasurableSet (Set.dissipate E n) := fun n => .biInter (Set.to_countable _) fun k _ => hE k
  have finite : ∀ n, ⨅ n, C.cell (E n) ≤ C.cell (Set.dissipate E n) := fun n => by
    induction n with
    | zero => rw [Set.dissipate_zero_nat]; exact iInf_le (fun n => C.cell (E n)) 0
    | succ n ih =>
      rw [Set.dissipate_succ, C.hCellIdentity _ _ (measurableGtENNReal n) (hE _)]
      exact le_inf ih (iInf_le (fun n => C.cell (E n)) _)
  refine RealValuedLattice.a_eq_b_directed_partial_sups (le_iInf fun n => C.cell_bound_comap_submodule (.iInter hE) (hE n) (Set.iInter_subset E n)) ?_
  rw [C.hCellEqReal _ (.iInter hE), ← Set.iInter_dissipate]
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n => (measurableGtENNReal n).nullMeasurableSet) Set.antitone_dissipate ⟨0, measure_ne_top _ _⟩)) fun n => ?_
  exact (RealValuedLattice.strict_monotone_le (finite n)).trans (C.hCellEqReal _ (measurableGtENNReal n)).le
private theorem cell_gt_comap_submodule {g : Ω → ℝ} (hg : Measurable g) (h : MemLp g 2 C.ν) :
    IsL2Filtration fun a => C.cell {ω | a ≤ g ω} := by
  refine MeasurableSetIciMeasureRealComplTheory.antitone_anti (fun a b hab => C.cell_bound_comap_submodule (hg measurableSet_Ici) (hg measurableSet_Ici)
    fun ω hω => hab.trans hω) (C.ν.map g) ?_ (fun a => ?_) ?_
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hg.aemeasurable).2 h
  · rw [map_measureReal_apply hg measurableSet_Ici]
    exact C.hCellEqReal _ (hg measurableSet_Ici)
  · rw [map_measureReal_apply hg .univ]
    exact C.matrix_eq_range
theorem cell_gt (f : Lp ℝ 2 C.ν) :
    IsL2Filtration fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω} :=
  C.cell_gt_comap_submodule (Lp.aestronglyMeasurable f).measurable_mk
    ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
def subMembership (f : Lp ℝ 2 C.ν) : L2Filtration L := L2Filtration.ofIsL2Filtration (fun a => C.cell {ω | a ≤ (Lp.aestronglyMeasurable f).mk f ω}) (C.cell_gt f)
theorem sub_membership_eq_cell (f : Lp ℝ 2 C.ν) {g : Ω → ℝ} (hg : Measurable g) (h : f =ᵐ[C.ν] g) (a : ℝ) :
    (C.subMembership f).step a = C.cell {ω | a ≤ g ω} := by
  refine C.cell_identity_comap_submodule ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici) (hg measurableSet_Ici) ?_
  filter_upwards [h, (Lp.aestronglyMeasurable f).ae_eq_mk] with ω h₁ h₂
  exact Iff.of_eq (congrArg (a ≤ ·) (h₂.symm.trans h₁))
private theorem exists_log_card {g : Ω → ℝ} (hg : Measurable g) (a : ℝ) : MeasurableSet {ω | a ≤ g ω} := hg measurableSet_Ici
private theorem exists_integral_model (f : Lp ℝ 2 C.ν) : ∃ g : Ω → ℝ, Measurable g ∧ f =ᵐ[C.ν] g :=
  ⟨_, (Lp.aestronglyMeasurable f).measurable_mk, (Lp.aestronglyMeasurable f).ae_eq_mk⟩
private theorem a_e_measurable_gt_volume (f g : Lp ℝ 2 C.ν) : AEMeasurable (fun ω => (f ω, g ω)) C.ν :=
  (Lp.aestronglyMeasurable f).aemeasurable.prodMk (Lp.aestronglyMeasurable g).aemeasurable
theorem sub_membership_identity_comap_submodule (f g : Lp ℝ 2 C.ν) : jointRankMeasure (C.subMembership f) (C.subMembership g) = C.ν.map fun ω => (f ω, g ω) := by
  obtain ⟨f', hf, efImpl⟩ := C.exists_integral_model f
  obtain ⟨g', hg, eg⟩ := C.exists_integral_model g
  rw [Measure.map_congr (efImpl.prodMk eg)]
  refine measure_identity _ _ fun a b => ?_
  rw [map_measureReal_apply (hf.prodMk hg) (measurableSet_Ici.prod measurableSet_Ici), C.sub_membership_eq_cell f hf efImpl,
    C.sub_membership_eq_cell g hg eg, ← C.hCellIdentity _ _ (exists_log_card hf a) (exists_log_card hg b), C.hCellEqReal _ ((exists_log_card hf a).inter (exists_log_card hg b))]
  rfl
theorem sub_membership_identity_sub_membership (f : Lp ℝ 2 C.ν) : (C.subMembership f).rankMeasure = C.ν.map f := by
  rw [rankMeasure, sub_membership_identity_comap_submodule, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (C.a_e_measurable_gt_volume f f)]
  rfl
theorem isometry_sub_membership : Isometry C.subMembership := by
  refine .of_dist_eq fun f g => (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq_integral_sq_sub, sub_membership_identity_comap_submodule, integral_map (C.a_e_measurable_gt_volume f g) (by fun_prop), dist_eq_norm,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
theorem sub_membership_eq_zero : C.subMembership 0 = 0 := by
  ext a
  rw [C.sub_membership_eq_cell 0 measurable_zero (Lp.coeFn_zero ..), step_eq_bot]
  split_ifs with h <;> simp [h, C.hCellEqTop, C.cell_eq_bot]
private theorem sub_membership_identity_private (f g : Lp ℝ 2 C.ν) : C.subMembership (f + g) = C.subMembership f ⊞₂ C.subMembership g ∧
    conePairing (C.subMembership f) (C.subMembership g) = inner ℝ f g ∧ ∀ a : ℝ≥0, C.subMembership ((a : ℝ) • f) = a • C.subMembership f :=
  add_eq_matrix_good_rule_towers (C := Set.univ) (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => C.isometry_sub_membership.dist_eq v w) C.sub_membership_eq_zero trivial trivial
theorem sub_membership_identity (f g : Lp ℝ 2 C.ν) : C.subMembership (f + g) = C.subMembership f ⊞₂ C.subMembership g := (C.sub_membership_identity_private f g).1
theorem sub_membership_identity_good_rule_towers (c : ℝ≥0) (f : Lp ℝ 2 C.ν) : C.subMembership ((c : ℝ) • f) = c • C.subMembership f := (C.sub_membership_identity_private f f).2.2 c
theorem matrix_eq_inner (f g : Lp ℝ 2 C.ν) : conePairing (C.subMembership f) (C.subMembership g) = inner ℝ f g := (C.sub_membership_identity_private f g).2.1
theorem sub_membership_comap_submodule (f : Lp ℝ 2 C.ν) : IsOpposite (C.subMembership f) (C.subMembership (-f)) := by
  rw [IsOpposite, ← sub_membership_identity, add_neg_cancel, sub_membership_eq_zero]
theorem sub_membership_good_rule_towers (f g : Lp ℝ 2 C.ν) : PairingsCancelOnSteps (C.subMembership f) (C.subMembership (-f)) (C.subMembership g) :=
  ((C.sub_membership_comap_submodule f).s_eq_step _).2 (by rw [matrix_eq_inner, matrix_eq_inner, inner_neg_right, add_neg_cancel])
def MeasurableSetCellCondition (S : L) : Prop := ∀ E, MeasurableSet E → S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ
theorem cell_in_proof_comap_submodule {E : Set Ω} (hE : MeasurableSet E) : C.MeasurableSetCellCondition (C.cell E) := fun F hF => by
  rw [← C.hCellIdentity E F hE hF, ← C.hCellIdentity E _ hE hF.compl, ← C.hCellIdentityComapSubmodule _ _ (hE.inter hF) (hE.inter hF.compl),
    Set.inter_union_compl]
private theorem cell_iff_comap_submodule (S : L) {E : Set Ω} (hE : MeasurableSet E) :
    S = S ⊓ C.cell E ⊔ S ⊓ C.cell Eᶜ ↔ val S ≤ val (S ⊓ C.cell E) + val (S ⊓ C.cell Eᶜ) :=
  MeasurableSetIciMeasureRealComplTheory.cell_iff_comap_submodule (C.is_compl_cell hE).disjoint S
private theorem cell_bound_private {S : L} {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : S = S ⊓ C.cell F ⊔ S ⊓ C.cell Fᶜ) :
    val (S ⊓ C.cell E) ≤ val (S ⊓ C.cell (E ∩ F)) + val (S ⊓ C.cell (E ∩ Fᶜ)) := by
  rw [C.hCellIdentity E F hE hF, C.hCellIdentity E _ hE hF.compl, ← inf_assoc, ← inf_assoc, ← C.cell_iff_comap_submodule _ hF]
  exact MeasurableSetIciMeasureRealComplTheory.cell_iff_add_bound_eq (C.is_compl_cell hF).disjoint h (C.cell_in_proof_comap_submodule hE F hF)
private theorem cell_bound_good_rule_towers (S : L) {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : Disjoint E F) : val (S ⊓ C.cell E) + val (S ⊓ C.cell F) ≤ val (S ⊓ C.cell (E ∪ F)) := by
  rw [C.hCellIdentityComapSubmodule E F hE hF]
  exact MeasurableSetIciMeasureRealComplTheory.add_bound_cell_iff_add_bound_eq (C.disjoint_cell hE hF h) S
private theorem real_eq_cell_good_rule_towers {S : L} (h : C.MeasurableSetCellCondition S) : ∃ μ : Measure Ω, μ ≤ C.ν ∧
    ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E) := by
  have le : ∀ E, MeasurableSet E → val (S ⊓ C.cell E) ≤ C.ν.real E :=
    fun E hE => (RealValuedLattice.strict_monotone_le inf_le_right).trans (C.hCellEqReal E hE).le
  obtain ⟨μ, _, hμ⟩ := real_identity_is_finite_measure_integrable_map_measure C.ν (fun E => val (S ⊓ C.cell E)) (fun _ _ => CompleteRankLattice.padic_val_rat_nonneg _) le
    fun E F hE hF disjointSpan => by
      refine le_antisymm ?_ (C.cell_bound_good_rule_towers S hE hF disjointSpan)
      have := C.cell_bound_private (hE.union hF) hE (h E hE)
      rwa [Set.union_inter_cancel_left, ← Set.sdiff_eq, Set.union_sdiff_cancel_left disjointSpan.le_bot] at this
  refine ⟨μ, Measure.le_iff.2 fun E hE => ?_, hμ⟩
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((hμ E hE).le.trans (le E hE))
private theorem matrix_eq_integral_comap_submodule {S : L} {μ : Measure Ω} (le : μ ≤ C.ν)
    (hμ : ∀ E, MeasurableSet E → μ.real E = val (S ⊓ C.cell E)) (f : Lp ℝ 2 C.ν) :
    conePairing (ofLatticeElement S) (C.subMembership f) = ∫ ω, f ω ∂μ := by
  have := isFiniteMeasure_of_le C.ν le
  obtain ⟨g, hg, e⟩ := C.exists_integral_model f
  have law : (finrankBound ⊥ S (C.subMembership f)).rankMeasure = μ.map g := measure_ext_of_ici_eq _ fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, CompleteRankLattice.sub_identity_directed_partial_sups, finrank_bound_eq_step, CompleteRankLattice.val_bot, sub_zero, sup_bot_eq,
      C.sub_membership_eq_cell f hg e, inf_comm]
    exact hμ _ (exists_log_card hg a)
  have mean := finrank_bound_eq_matrix ⊥ S (C.subMembership f)
  rw [of_lattice_element_bot, matrix_eq_zero_distance_under_scaling, sub_zero, L2Filtration.firstMoment, law, integral_map hg.aemeasurable (by fun_prop)] at mean
  rw [← mean]
  exact integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_eq e).symm
theorem s_eq_step_shift_is_compl (S : L) : C.MeasurableSetCellCondition S ↔ ∀ f, L2Filtration.PairingsCancelAt (C.subMembership f) (C.subMembership (-f)) S := by
  refine ⟨fun h f => ?_, fun h E hE => ?_⟩
  · obtain ⟨μ, le, hμ⟩ := C.real_eq_cell_good_rule_towers h
    rw [L2Filtration.PairingsCancelAt, C.matrix_eq_integral_comap_submodule le hμ, C.matrix_eq_integral_comap_submodule le hμ,
      integral_congr_ae ((Measure.absolutelyContinuous_of_le le).ae_le (Lp.coeFn_neg f))]
    simp only [Pi.neg_apply, integral_neg, add_neg_cancel]
  · let f : Lp ℝ 2 C.ν := indicatorConstLp 2 hE (measure_ne_top _ _) 1
    have measurableGtENNReal : Measurable (E.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hE
    have efImpl : f =ᵐ[C.ν] E.indicator fun _ => 1 := indicatorConstLp_coeFn
    have atom : (C.subMembership f).rankMeasure {1 / 2} = 0 := by
      rw [sub_membership_identity_sub_membership, Measure.map_congr efImpl, Measure.map_apply measurableGtENNReal (measurableSet_singleton _)]
      refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
      by_cases h : ω ∈ E <;> norm_num [h] at hω
    have cut := ((C.sub_membership_comap_submodule f).s_eq_step_shift_is_compl S).1 (h f) _ atom
    rw [C.sub_membership_eq_cell f measurableGtENNReal efImpl, C.sub_membership_eq_cell (-f) measurableGtENNReal.neg ((Lp.coeFn_neg f).trans efImpl.neg)] at cut
    convert cut using 4 <;> ext ω <;> by_cases h : ω ∈ E <;> norm_num [h]
private theorem sub_membership_step {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) (f : Lp ℝ 2 C.ν) (a : ℝ) :
    C.MeasurableSetCellCondition ((z ⊞₂ C.subMembership f).step a) :=
  (C.s_eq_step_shift_is_compl _).2 fun k =>
    (C.sub_membership_comap_submodule k).step_in_proof (fun b => (C.s_eq_step_shift_is_compl _).1 (h b) k) (C.sub_membership_good_rule_towers k f) a
section MeasureProdCondition
variable {z : L2Filtration L} {μ : Measure (Ω × ℝ)} [IsFiniteMeasure μ]
  (measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a))
  (g : Lp ℝ 2 C.ν) {g' : Ω → ℝ} (hg : Measurable g') (eg : g =ᵐ[C.ν] g')
include measurableSetReal hg eg
private theorem sub_membership_eq_add : (z ⊞₂ C.subMembership g).rankMeasure = μ.map fun p => p.2 + g' p.1 := by
  have pair : jointRankMeasure z (C.subMembership g) = μ.map fun p => (p.2, g' p.1) := measure_identity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.sub_membership_eq_cell g hg eg, inf_comm,
      ← measurableSetReal _ _ (exists_log_card hg b)]
    exact congrArg _ (Set.ext fun p => and_comm)
  rw [measure_identity_is_closed_membership, pair, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
private theorem real_le_cell (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b) := by
  have below : ∀ δ > 0, μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} ≤ val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step (b - δ)) := by
    intro δ hδ
    obtain ⟨m, le, hm⟩ := C.real_eq_cell_good_rule_towers (C.sub_membership_step h g (b - δ))
    have := isFiniteMeasure_of_le C.ν le
    have subLabelledTensors := MeasurableSetIciMeasureRealComplTheory.add_bound_top (μ := μ) (ν := m) hg (b := b - δ) hδ (fun s F hF hs => ?_) hE
    · rw [sub_add_cancel] at subLabelledTensors
      rw [inf_comm, ← hm E hE]
      exact ENNReal.toReal_mono (measure_ne_top _ _) subLabelledTensors
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ((measurableSetReal F _ hF).le.trans ?_)
    refine le_trans (RealValuedLattice.strict_monotone_le (le_inf ?_ inf_le_left)) (hm F hF).ge
    have add := step_bound_in_proof_sq_eq_sq_value_nonneg_le z (C.subMembership g) (b - δ - s) s
    rw [sub_add_cancel, C.sub_membership_eq_cell g hg eg] at add
    exact (le_inf inf_le_right (inf_le_left.trans (C.cell_bound_comap_submodule hF (exists_log_card hg s) hs))).trans add
  have lim := ((MeasurableSetIciMeasureRealComplTheory.tendsto_gt_real (ρ := (z ⊞₂ C.subMembership g).rankMeasure) b).sub_const
    (val ((z ⊞₂ C.subMembership g).step b))).const_add (val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b))
  simp only [rank_measure_ici_eq_val_step, sub_self, add_zero] at lim
  refine ge_of_tendsto' lim fun n => ?_
  have pos : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  linarith [below _ pos, RealValuedLattice.sub_le_add (C.cell E) ((z ⊞₂ C.subMembership g).anti (sub_le_self b pos.le))]
private theorem real_eq_cell_comap_submodule (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) {E : Set Ω} (hE : MeasurableSet E) (b : ℝ) :
    μ.real {p | p.1 ∈ E ∧ b ≤ p.2 + g' p.1} = val (C.cell E ⊓ (z ⊞₂ C.subMembership g).step b) := by
  have sum : Measurable fun p : Ω × ℝ => p.2 + g' p.1 := by fun_prop
  have inside := C.real_le_cell measurableSetReal g hg eg h hE b
  have heightOneSpectrumValuationNodePair := C.real_le_cell measurableSetReal g hg eg h hE.compl b
  have parts := (MeasurableSetIciMeasureRealComplTheory.add_bound_cell_iff_add_bound_eq (C.is_compl_cell hE).disjoint ((z ⊞₂ C.subMembership g).step b)).trans
    (RealValuedLattice.strict_monotone_le inf_le_left)
  have split := measureReal_inter_add_sdiff (μ := μ) (s := {p | b ≤ p.2 + g' p.1}) (measurable_fst hE)
  rw [← rank_measure_ici_eq_val_step, C.sub_membership_eq_add measurableSetReal g hg eg, map_measureReal_apply sum measurableSet_Ici, inf_comm _ (C.cell E),
    inf_comm _ (C.cell Eᶜ)] at parts
  rw [Set.sdiff_eq, Set.inter_comm, Set.inter_comm _ (_ᶜ)] at split
  exact le_antisymm inside (le_of_add_le_add_right (parts.trans (split.ge.trans (add_le_add le_rfl heightOneSpectrumValuationNodePair))))
end MeasureProdCondition
theorem real_eq_cell {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) : ∃ μ : Measure (Ω × ℝ), IsFiniteMeasure μ ∧
    μ.map Prod.fst = C.ν ∧ μ.map Prod.snd = z.rankMeasure ∧
    (∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a)) ∧
    ∀ f g : Lp ℝ 2 C.ν, jointRankMeasure (C.subMembership f) (z ⊞₂ C.subMembership g) = μ.map fun p => (f p.1, p.2 + g p.1) := by
  choose m le hm using fun a => C.real_eq_cell_good_rule_towers (h a)
  have := fun a => isFiniteMeasure_of_le C.ν (le a)
  have anti : Antitone m := fun a b hab => Measure.le_iff.2 fun E hE =>
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hm b E hE).le.trans ((RealValuedLattice.strict_monotone_le (inf_le_inf_right _ (z.anti hab))).trans (hm a E hE).ge))
  obtain ⟨μ, fst, hμ⟩ := MeasurableSetIciMeasureRealComplTheory.ici_identity_top le anti (ρ := z.rankMeasure)
    (fun a => by rw [hm a _ .univ, C.hCellEqTop, inf_top_eq, rank_measure_ici_eq_val_step]) (by rw [rank_measure_univ, C.matrix_eq_range])
  have fin : IsFiniteMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, fst]
    exact measure_lt_top _ _⟩
  have measurableSetReal : ∀ E a, MeasurableSet E → μ.real (E ×ˢ Set.Ici a) = val (C.cell E ⊓ z.step a) := fun E a hE => by
    rw [Measure.real, hμ E a hE, inf_comm]
    exact hm a E hE
  refine ⟨μ, fin, fst, (measure_ext_of_ici_eq z fun a => ?_).symm, measurableSetReal, fun f g => ?_⟩
  · rw [map_measureReal_apply measurable_snd measurableSet_Ici, ← Set.univ_prod, measurableSetReal _ _ .univ, C.hCellEqTop,
      top_inf_eq]
  obtain ⟨f', hf, efImpl⟩ := C.exists_integral_model f
  obtain ⟨g', hg, eg⟩ := C.exists_integral_model g
  have e : (fun p : Ω × ℝ => (f p.1, p.2 + g p.1)) =ᵐ[μ] fun p => (f' p.1, p.2 + g' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable
      (show ∀ᵐ ω ∂μ.map Prod.fst, f ω = f' ω ∧ g ω = g' ω by rw [fst]; exact efImpl.and eg)] with p hp
    rw [hp.1, hp.2]
  rw [Measure.map_congr e]
  refine measure_identity _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), C.sub_membership_eq_cell f hf efImpl]
  exact C.real_eq_cell_comap_submodule measurableSetReal g hg eg h (exists_log_card hf a) b
theorem sub_membership_identity_l2_filtration {z : L2Filtration L} (h : ∀ a, C.MeasurableSetCellCondition (z.step a)) (f g : Lp ℝ 2 C.ν) :
    z ⊞₂ C.subMembership f ⊞₂ C.subMembership g = z ⊞₂ C.subMembership (f + g) ∧ ∀ a, C.MeasurableSetCellCondition ((z ⊞₂ C.subMembership f).step a) :=
  ⟨by rw [(C.sub_membership_comap_submodule g).elim_shift_eq (fun a => (C.s_eq_step_shift_is_compl _).1 (h a) g) (C.sub_membership_good_rule_towers g f), sub_membership_identity],
    C.sub_membership_step h f⟩
def tagInProof {L' : Type*} [CompleteRankLattice L'] (φ : BoundedLatticeHom L L') (hvImpl : ∀ a, val (φ a) = val a) : MeasurableSpaceMeasureFinCellData Ω L' where
  ν := C.ν
  fin := C.fin
  cell E := φ (C.cell E)
  hCellEqTop := by rw [C.hCellEqTop]; exact φ.map_top'
  hCellIdentity E F hE hF := by rw [C.hCellIdentity E F hE hF]; exact φ.map_inf' _ _
  hCellIdentityComapSubmodule E F hE hF := by rw [C.hCellIdentityComapSubmodule E F hE hF]; exact φ.map_sup' _ _
  hCellEqReal E hE := by rw [hvImpl, C.hCellEqReal E hE]
def comapSubmodule {Ω' : Type*} [MeasurableSpace Ω'] (π : Ω → Ω') (hπ : Measurable π) : MeasurableSpaceMeasureFinCellData Ω' L where
  ν := C.ν.map π
  fin := inferInstance
  cell E := C.cell (π ⁻¹' E)
  hCellEqTop := C.hCellEqTop
  hCellIdentity E F hE hF := C.hCellIdentity _ _ (hπ hE) (hπ hF)
  hCellIdentityComapSubmodule E F hE hF := C.hCellIdentityComapSubmodule _ _ (hπ hE) (hπ hF)
  hCellEqReal E hE := by rw [C.hCellEqReal _ (hπ hE), map_measureReal_apply hπ hE]
end MeasurableSpaceMeasureFinCellData

end ArithmeticProofFramework
