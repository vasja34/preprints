-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FiltrationIsometry
import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.SubRange

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R]
def genClosure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) (ι : Type) [Fintype ι] : Set (M.Sub ι) :=
  {A | ∀ ε > 0, ∃ B, SubmoduleSystem.GeneratedBy 𝒰 ι B ∧ RealValuedLattice.rankDistance A B < ε}
theorem sub_gt_gen_closure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleBotMemInfMemBotMemData R M.W
    fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.genClosure 𝒰 ι} :=
  (closed_under_generated (SubmoduleSystem.bot_inf_gt 𝒰)).range_gt
def submoduleSystemGenClosure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.{u} R :=
  SubmoduleSystem.subringLinearMap M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ M.genClosure 𝒰 ι}) (sub_gt_gen_closure M 𝒰)
theorem submodule_system_gt_rel_gen_closure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) :
    SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (submoduleSystemGenClosure M 𝒰) fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩ :=
  rel_gt (closed_under_generated (SubmoduleSystem.bot_inf_gt 𝒰))
theorem submodule_system_gt_rel_finite_mass_submodule_system (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : StrictSubRelRelMapDataMeasuredSubmoduleSystem
    (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemGenClosure M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (submodule_system_gt_rel_gen_closure M 𝒰)) :=
  sub_rel (closed_under_generated (SubmoduleSystem.bot_inf_gt 𝒰)) fun _ _ => (RealValuedLattice.s_inclusion_antisymm_eq _).le
def gen (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : FiniteMassSubmoduleSystem.{u} R := FiniteMassSubmoduleSystem.subringLinearMap
  (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemGenClosure M 𝒰) (fun A B => M.rel (⟨A.1, A.2.1⟩ : M.Sub _) ⟨B.1, B.2.1⟩) (submodule_system_gt_rel_gen_closure M 𝒰))
  (submodule_system_gt_rel_finite_mass_submodule_system M 𝒰)
def genGenClosure (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) : (M.gen 𝒰).toSubmoduleSystem.Hom M.toSubmoduleSystem where
  app ι _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  app_map _ _ := rfl
  app_comap _ _ := rfl
section Gen
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem gen_in_proof_gen_closure : SubAppCondition (M.genGenClosure 𝒰) := fun _ _ _ => rfl
theorem a_membership_gen_closure {A : M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι A) : A ∈ M.genClosure 𝒰 ι := fun ε hε => ⟨A,h,by rwa [RealValuedLattice.value_eq_zero_directed_partial_sups]⟩
theorem range_identity_gen_closure : Set.range ((M.genGenClosure 𝒰).app ι) = M.genClosure 𝒰 ι :=
  (closed_under_generated (SubmoduleSystem.bot_inf_gt 𝒰)).range_inclusion_app
private theorem gen_eq_u : ∀ U ∈ 𝒰, ∃ V ∈ (M.genGenClosure 𝒰).app Unit ⁻¹' 𝒰, (M.genGenClosure 𝒰).app Unit V = U := by
  intro U hU
  obtain ⟨V, rfl⟩ := range_identity_gen_closure.ge (a_membership_gen_closure (.gen hU))
  exact ⟨V, hU, rfl⟩
theorem gen_eq_univ_gen_closure : (M.gen 𝒰).genClosure ((M.genGenClosure 𝒰).app Unit ⁻¹' 𝒰) ι = Set.univ :=
  Set.eq_univ_of_forall fun A ε hε => by
    obtain ⟨B, hB, d⟩ := range_identity_gen_closure.le ⟨A, rfl⟩ ε hε
    obtain ⟨B', hB', rfl⟩ := (M.genGenClosure 𝒰).pow_identity_app_bot gen_eq_u hB
    exact ⟨B', hB', by rwa [gen_in_proof_gen_closure.rank_distance_app] at d⟩
theorem genClosure.nontrivial_tensor_product : RealValuedLattice.rankClosure (M.genClosure 𝒰 ι) ⊆ M.genClosure 𝒰 ι := (RealValuedLattice.s_inclusion_antisymm_eq {X : M.Sub ι | SubmoduleSystem.GeneratedBy 𝒰 ι X}).le
theorem genClosure.mono {𝒱 : Set (M.Sub Unit)} (h : 𝒰 ⊆ M.genClosure 𝒱 Unit) : M.genClosure 𝒰 ι ⊆ M.genClosure 𝒱 ι := fun _ hA =>
  genClosure.nontrivial_tensor_product fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨B, (closed_under_generated (SubmoduleSystem.bot_inf_gt 𝒱)).generated_mem h hB, d⟩
theorem genClosure.e_nn_real_identity {N : FiniteMassSubmoduleSystem.{u} R} {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) {𝒱 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ N.genClosure 𝒱 Unit) {A : M.Sub ι} (hA : A ∈ M.genClosure 𝒰 ι) : φ.app ι A ∈ N.genClosure 𝒱 ι :=
  genClosure.mono (𝒰 := φ.app Unit '' 𝒰) (Set.forall_mem_image.2 h) fun ε hε =>
    let ⟨B, hB, d⟩ := hA ε hε
    ⟨_, φ.matrix_ne_nat_abs (fun _ hU => .gen (Set.mem_image_of_mem _ hU)) hB, (hφ.rank_distance_app A B).trans_lt d⟩
theorem genClosure.app_identity_gen_closure {N : FiniteMassSubmoduleSystem.{u} R} {φ ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) (hψ : SubAppCondition ψ)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) {A : M.Sub ι} (hA : A ∈ M.genClosure 𝒰 ι) : φ.app ι A = ψ.app ι A := by
  refine RealValuedLattice.eq_of_rel_add_rel_eq_zero (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.rank_distance_nonneg ..))
  obtain ⟨B, hB, d⟩ := hA (ε / 2) (half_pos hε)
  have triImpl := RealValuedLattice.rel_triangle (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [hφ.rank_distance_app, φ.app_identity_real_valued_lattice h hB, hψ.rank_distance_app, RealValuedLattice.sup_comm_inf_comm_eq B] at triImpl
  linarith
theorem range_eq_step :
    Set.range (mapFiltration (M.genGenClosure 𝒰) (gen_in_proof_gen_closure Unit)) = {y | ∀ a, y.step a ∈ M.genClosure 𝒰 Unit} := by
  rw [← range_identity_gen_closure]
  exact L2Filtration.range_map_rank_preserving _ (gen_in_proof_gen_closure Unit) (M.genGenClosure 𝒰).app_eq_top (M.genGenClosure 𝒰).app_identity
theorem ClosedAppSubAppData.app_identity_finite_mass_systems {G : Type} [Group G] (a : ClosedAppSubAppData G M) (h : ∀ g, ∀ U ∈ 𝒰, (a.hom g).app Unit U ∈ M.genClosure 𝒰 Unit) :
    ∃ b : ClosedAppSubAppData G (M.gen 𝒰), ∀ g ι [Fintype ι] A,
      (M.genGenClosure 𝒰).app ι ((b.hom g).app ι A) = (a.hom g).app ι ((M.genGenClosure 𝒰).app ι A) := by
  let b : G → (M.gen 𝒰).toSubmoduleSystem.Hom (M.gen 𝒰).toSubmoduleSystem := fun g =>
    (closed_under_generated (SubmoduleSystem.bot_inf_gt 𝒰)).lift ((a.hom g).comp (M.genGenClosure 𝒰)) fun _ _ A =>
      genClosure.e_nn_real_identity (a.cone_step g) (h g) (range_identity_gen_closure.le (Set.mem_range_self A))
  have hb : ∀ g ι [Fintype ι] A,
      (M.genGenClosure 𝒰).app ι ((b g).app ι A) = (a.hom g).app ι ((M.genGenClosure 𝒰).app ι A) := fun _ _ _ _ => rfl
  refine ⟨⟨⟨b, fun ι _ A => gen_in_proof_gen_closure.injective_algebra_map ?_, fun g g' ι _ A => gen_in_proof_gen_closure.injective_algebra_map ?_⟩,
    fun g ι _ A => ?_⟩, hb⟩
  · rw [hb, a.one]
  · rw [hb, hb, hb, a.mul]
  · rw [← gen_in_proof_gen_closure, hb, a.logLeNatAbs, gen_in_proof_gen_closure]
end Gen
theorem to_ring_hom_eq_algebra_map {T : Type} (M N : FiniteMassSubmoduleSystem.{u} R) (U : Option T → M.Sub Unit) (V : Option T → N.Sub Unit)
    (hU : U none = ⊤) (hV : V none = ⊤) (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (U (a i))) =
      rank (M := N) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) (V (a i)))) :
    ∃ φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ j, φ.app Unit (U j) = V j) ∧
      ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), rank (M := N) (φ.app ι A) = rank A :=
  sub_range hU hV h hgen
theorem submodule_system_app_identity_eq {M N : FiniteMassSubmoduleSystem.{u} R} {𝒰 : Set (M.Sub Unit)} (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure 𝒰 ι = Set.univ)
    {φ ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : SubAppCondition φ) (hψ : SubAppCondition ψ) (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) :
    φ = ψ := SubmoduleSystem.Hom.ext fun ι _ _ => genClosure.app_identity_gen_closure hφ hψ h (by rw [hgen]; trivial)
theorem sub_eq_app {T G : Type} [Group G] [MulAction G T] (M : FiniteMassSubmoduleSystem.{u} R) (U : T → M.Sub Unit)
    (hgen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (h : ∀ (g : G) {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((a i).elim ⊤ U)) =
      rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((a i).elim ⊤ fun j => U (g • j)))) :
    ∃ b : ClosedAppSubAppData G M, ∀ g j, (b.hom g).app Unit (U j) = U (g • j) := by
  have gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range fun o : Option T => o.elim ⊤ U) ι = Set.univ := fun ι _ =>
    Set.eq_univ_of_univ_subset ((hgen ι).ge.trans (genClosure.mono (Set.range_subset_iff.2 fun j =>
      a_membership_gen_closure (.gen ⟨some j, rfl⟩))))
  choose φ hφ comapBound using fun g : G => to_ring_hom_eq_algebra_map M M (fun o => o.elim ⊤ U) (fun o => o.elim ⊤ fun j => U (g • j))
    rfl rfl gen (h g)
  have app : ∀ g j, (φ g).app Unit (U j) = U (g • j) := fun g j => hφ g (some j)
  have one : φ 1 = SubmoduleSystem.Hom.idImpl _ := submodule_system_app_identity_eq hgen (comapBound 1) (SubAppCondition.id_impl M)
    (Set.forall_mem_range.2 fun j => by rw [app, one_smul, SubmoduleSystem.Hom.app_eq_a])
  have mul : ∀ g g', φ (g * g') = (φ g).comp (φ g') := fun g g' =>
    submodule_system_app_identity_eq hgen (comapBound _) (SubAppCondition.comp (comapBound g') (comapBound g))
      (Set.forall_mem_range.2 fun j => by rw [SubmoduleSystem.Hom.app_identity_order_on_submodules, app, app, app, mul_smul])
  exact ⟨⟨⟨φ, fun _ _ _ => by rw [one, SubmoduleSystem.Hom.app_eq_a], fun _ _ _ _ _ => by rw [mul, SubmoduleSystem.Hom.app_identity_order_on_submodules]⟩, comapBound⟩, app⟩
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
