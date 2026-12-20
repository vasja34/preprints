-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubmoduleSystemSInf
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubTopSumPermData
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sub_membership_gaussian_geometry (A : ArithmeticGaussianGeometry) : (⊤ : A.M.Sub Unit) ∈ A.stepSubspaces := A.toGaussianGeometry.sub_membership_gaussian_geometry
theorem sub_membership_gaussian_models (A : ArithmeticGaussianGeometry) : (⊥ : A.M.Sub Unit) ∈ A.stepSubspaces := A.toGaussianGeometry.sub_membership_gaussian_models
theorem submodule_system_gen {U : A.M.Sub Unit} (h : U ∈ A.stepSubspaces) : A.IsStepGenerated U := SubmoduleSystem.GeneratedBy.gen h
theorem sub_in_proof_lattice_systems_and_degrees : A.IsStepGenerated (⊥ : A.M.Sub ι) := SubmoduleSystem.GeneratedBy.bot ι
theorem sub_in_proof_is_step_generated : A.IsStepGenerated (⊤ : A.M.Sub ι) := SubmoduleSystem.GeneratedBy.top ι
theorem submodule_system_inf {S S' : A.M.Sub ι} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (S ⊓ S') := SubmoduleSystem.GeneratedBy.inf h h'
theorem submodule_system_sup {S S' : A.M.Sub ι} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (S ⊔ S') := SubmoduleSystem.GeneratedBy.sup h h'
theorem sub_in_proof_sub_hi (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (S.map t : A.M.Sub κ) := SubmoduleSystem.GeneratedBy.map t h
theorem comap_submodule_sub (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.IsStepGenerated S) : A.IsStepGenerated (S.comap t : A.M.Sub ι) :=
  SubmoduleSystem.GeneratedBy.comap t h
theorem sub_submodule_system (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated (restrictedKernel t S) :=
  submodule_system_inf h (comap_submodule_sub _ sub_in_proof_lattice_systems_and_degrees)
theorem submodule_system_direct_sum_submodules {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.IsStepGenerated S) (h' : A.IsStepGenerated S') : A.IsStepGenerated (directSumSubspace S S') :=
  SubmoduleSystem.GeneratedBy.specialize_direct_sum h h'
theorem submodule_system_sub_sub_hi {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) :
    A.IsStepGenerated (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) := SubmoduleSystem.GeneratedBy.product_submodules h
theorem submodule_system_sub {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.IsStepGenerated (S j)) : A.IsStepGenerated (⨅ j, S j) :=
  FiniteMassSubmoduleSystem.submodule_system_s_inf (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem submodule_system {U : ι → A.M.Sub Unit} (h : ∀ j, A.IsStepGenerated (U j)) : A.IsStepGenerated (BinaryForms.piSubspace U) :=
  submodule_system_sub fun j => comap_submodule_sub _ (h j)
theorem act_app (g : renamingGroup MixedAlphabetIndex) {S : A.M.Sub ι} (h : A.IsStepGenerated S) : A.IsStepGenerated ((A.act.hom g).app ι S) := h.arithmetic_action_impl g

theorem closed_sub {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.stepSubspaces, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.IsStepGenerated S → A.IsStepGenerated S' →
      P ι S → P κ S' → P (ι ⊕ κ) (directSumSubspace S S'))
    (permSubHI : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.IsStepGenerated S → P ι S → P κ (reindexSubspace e S))
    (himgImpl : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.IsStepGenerated S →
      Function.Injective g.mulVec → P ι S → P κ (rationalImage g S))
    (hCutEqMin : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.IsStepGenerated S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (firstProjection S))
    {S : A.M.Sub ι} (h : A.IsStepGenerated S) : P ι S := by
  have closed : SubTopSumPermData fun ι _ (S : A.M.Sub ι) => A.IsStepGenerated S ∧ P ι S :=
    { top := ⟨sub_in_proof_is_step_generated, step ⊤ A.sub_membership_gaussian_geometry⟩
      sum := fun h h' => ⟨submodule_system_direct_sum_submodules h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨sub_in_proof_sub_hi _ h.1, permSubHI e _ h.1 h.2⟩
      evalDistinct := fun g _ hg h => ⟨sub_in_proof_sub_hi _ h.1, himgImpl g _ h.1 hg h.2⟩
      flat := fun h => ⟨comap_submodule_sub _ h.1, (hCutEqMin _ h.1 h.2).1⟩
      elimSubHI := fun h => ⟨sub_in_proof_sub_hi _ h.1, (hCutEqMin _ h.1 h.2).2⟩ }
  exact (closed.gen_bot (fun U hU => ⟨submodule_system_gen hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem IsFiniteStepGenerated.total_degree_eq_c {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.IsStepGenerated S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFiniteStepGenerated y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ sub_in_proof_is_step_generated, e ▸ sub_in_proof_lattice_systems_and_degrees, hs _ e]
theorem IsFiniteStepGenerated.sub_bound_telescope (hz : A.IsFiniteStepGenerated z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.IsFiniteStepGenerated y :=
  IsFiniteStepGenerated.total_degree_eq_c hz.1 (Set.forall_mem_range.2 hz.2) h
theorem IsFiniteStepGenerated.aeval_iff : A.IsFiniteStepGenerated 0 :=
  IsFiniteStepGenerated.total_degree_eq_c Set.finite_empty (by simp) fun a => by rw [L2Filtration.step_eq_bot]; split_ifs <;> simp
theorem IsFiniteStepGenerated.adjoin_eq_top {S : A.M.Sub Unit} (h : A.IsStepGenerated S) : A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement S) :=
  IsFiniteStepGenerated.total_degree_eq_c (Set.finite_singleton S) (by simpa using h) fun a => by rw [L2Filtration.step_eq_bot_comp_step]; split_ifs <;> simp
theorem IsFiniteStepGenerated.smul (h : A.IsFiniteStepGenerated y) (ξ : ℝ≥0) : A.IsFiniteStepGenerated (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul']; exact IsFiniteStepGenerated.aeval_iff
  · exact h.sub_bound_telescope fun a => .inr (.inr ⟨_, (L2Filtration.step_bound_in_proof hξ y a).symm⟩)
theorem IsFiniteStepGenerated.nat_abs_in_proof (h : A.IsFiniteStepGenerated y) (c : ℝ) : A.IsFiniteStepGenerated (y.shift c) :=
  h.sub_bound_telescope fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFiniteStepGenerated.inl_condition_le_dist (h : A.IsFiniteStepGenerated y) (a : ℝ≥0) : A.IsFiniteStepGenerated (y.truncate a) :=
  h.sub_bound_telescope fun b => by rw [L2Filtration.step_identity]; split_ifs <;> simp
theorem IsFiniteStepGenerated.inl_bound (h : A.IsFiniteStepGenerated y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFiniteStepGenerated (y.discretize δ θ hδ) :=
  h.sub_bound_telescope fun _ => .inr (.inr ⟨_, rfl⟩)
theorem IsFiniteStepGenerated.valuation_strict_bound (h : A.IsFiniteStepGenerated y) (g : renamingGroup MixedAlphabetIndex) : A.IsFiniteStepGenerated (A.toGaussianGeometry.actFiltration g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => act_app g (h.2 a)⟩
theorem IsFiniteStepGenerated.box (h : A.IsFiniteStepGenerated y) (h' : A.IsFiniteStepGenerated z) : A.IsFiniteStepGenerated (y ⊞₂ z) :=
  ⟨L2Filtration.range_step_low_step_ftop_data h.1 h'.1, L2Filtration.step_membership (𝒟 := {S | A.IsStepGenerated S}) (fun _ => FiniteMassSubmoduleSystem.submodule_system_s_sup)
    (fun _ => FiniteMassSubmoduleSystem.submodule_system_s_inf) h.1 h'.1 h.2 h'.2⟩
theorem at_top_submodule_system {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    ∀ᶠ I : Finset MixedAlphabetIndex in atTop, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.elim_condition_mono_finite hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem IsFiniteStepGenerated.exists_elim_inr_subring (h : A.IsFiniteStepGenerated y) :
    ∃ I : Finset MixedAlphabetIndex, ∀ I' ⊇ I, ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset MixedAlphabetIndex in atTop, ∀ S ∈ Set.range y.step, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => at_top_submodule_system (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem res_eq_red (y : A.M.F) (a : ℝ) : (A.reduceFiltration P y).step a = A.red P (y.step a) := rfl
theorem res_identity (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration P (ξ • y) = ξ • A.reduceFiltration P y := L2Filtration.lipschitz_with_mk_one_eq _ _ _ ξ y
theorem res_identity_shift (y : A.M.F) (c : ℝ) : A.reduceFiltration P (y.shift c) = (A.reduceFiltration P y).shift c := rfl
theorem res_identity_sub_hi (y : A.M.F) (a : ℝ≥0) : A.reduceFiltration P (y.truncate a) = (A.reduceFiltration P y).truncate a :=
  L2Filtration.step_identity_apply_ite_eq_comp_step _ _ _ a y
theorem res_identity_sub_hi_lattice_systems_and_degrees (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFiltration P (y.discretize δ θ hδ) = (A.reduceFiltration P y).discretize δ θ hδ := rfl
theorem res_identity_renaming_group (g : renamingGroup MixedAlphabetIndex) (y : A.M.F) : A.reduceFiltration P (A.toGaussianGeometry.actFiltration g y) = (A.res P).actFiltration g (A.reduceFiltration P y) :=
  L2Filtration.ext (funext fun a => A.red_act P g Unit (y.step a))
theorem res_identity_lattice_systems_and_degrees {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  L2Filtration.ext (funext fun a => A.red_step_F P x a h)
theorem res_eq_red_sub_hi (S : A.M.Sub Unit) : A.reduceFiltration P (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement (A.red P S) := L2Filtration.step_identity_apply_ite_eq _ _ _ S
theorem res_identity_rank_measure (y : A.M.F) : (A.reduceFiltration P y).rankMeasure = y.rankMeasure := L2Filtration.step_identity_eq _ _ _ y
theorem res_identity_reduce_filtration (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment := L2Filtration.measurable_snd_eq _ _ _ y
theorem res_identity_radius (y : A.M.F) : radius (A.reduceFiltration P y) = radius y := (L2Filtration.matrix_identity_finite_mass_systems _ _ _ y y).2
theorem dist_bound_sub_hi : LipschitzWith 1 (A.reduceFiltration P) := L2Filtration.lipschitz_with_in_proof _ (A.rank_red P) (A.red_eq_top_arithmetic_gaussian_geometry P)
theorem matrix_bound_sub_hi (y z : A.M.F) : conePairing y z ≤ conePairing (A.reduceFiltration P y) (A.reduceFiltration P z) := (L2Filtration.matrix_identity_finite_mass_systems _ _ _ y z).1
theorem support_monomial_res {y : A.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) : BinaryForms.IsIntegerStepWithin (A.reduceFiltration P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.red_eq_top_arithmetic_gaussian_geometry P),
    (congrArg (A.red P) h.2.2).trans (L2Filtration.bot_identity_comp_step _ (A.rank_red P))⟩

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
