-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.FinrankLeMinpoly
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.GenClosure
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize
public import ArithmeticFoundation.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Sub.monotone_l_le (f : M.subalgebraEnd) {A B : M.Sub ι} (h : A ≤ B) : A.subRealValuedLattice f ≤ B.subRealValuedLattice f :=
  Submodule.map_mono h

def Sub.DerivationIntermediateFieldCondition (f : Module.End R M.W) (S : M.Sub ι) : Prop := ∀ x ∈ S.1, (fun i => f (x i)) ∈ S.1

omit [Fintype κ] in
theorem arithmetic_action_identity_derivation_intermediate_field_condition (f : Module.End R M.W) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction M.W t (fun i => f (x i)) = fun k => f (arithmeticAction M.W t x k) := by
  funext k
  simp [arithmetic_action_eq_sum]

theorem GeneratedBy.intermediate_field_algebraic_numbers {𝒰 : Set (M.Sub Unit)} {f : Module.End R M.W} (h : ∀ U ∈ 𝒰, U.DerivationIntermediateFieldCondition f) {S : M.Sub ι}
    (hS : GeneratedBy 𝒰 ι S) : S.DerivationIntermediateFieldCondition f := by
  induction hS with
  | gen hU => exact h _ hU
  | bot =>
    intro x hx
    rw [Sub.sub_iff_s_identity.1 hx, Sub.sub_iff_s_identity]
    exact funext fun _ => map_zero f
  | inf _ _ a b => exact fun x hx => ⟨a x hx.1, b x hx.2⟩
  | sup _ _ a b =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Sub.add_iff_s_identity.1 hx
    exact Sub.add_iff_s_identity.2 ⟨_, a y hy, _, b z hz, funext fun _ => (map_add f _ _).symm⟩
  | map t _ a =>
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, a x hx, arithmetic_action_identity_derivation_intermediate_field_condition f t x⟩
  | comap t _ a =>
    intro x hx
    rw [Sub.submodule_system_iff_arithmetic_action, arithmetic_action_identity_derivation_intermediate_field_condition]
    exact a _ hx

theorem Sub.sub_iff_derivation_intermediate_field_condition {e : M.subalgebraEnd} (he : e * e = e) (S : M.Sub ι) :
    S = (S ⊓ Sub.subRealValuedLattice e ⊤) ⊔ (S ⊓ Sub.subRealValuedLattice (1 - e) ⊤) ↔ S.DerivationIntermediateFieldCondition e.1 := by
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  constructor
  · intro h x hx
    rw [h] at hx
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Sub.add_iff_s_identity.1 hx
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [idem]) hy
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    exact Sub.add_iff_s_identity.2 ⟨fun i => e.1 (x i), ⟨h x hx, x, trivial, rfl⟩,
      fun i => (1 - e).1 (x i), ⟨S.1.sub_mem hx (h x hx), x, trivial, rfl⟩, funext fun i => by simp⟩
end SubmoduleSystem

namespace FiniteMassSubmoduleSystem
open RadialMetricAction SubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]

theorem sub_identity_derivation_intermediate_field_condition {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Injective f.1) (S : M.Sub Unit) :
    rank (S.subRealValuedLattice f : M.Sub Unit) = rank S := by
  obtain ⟨Γ, hΓ, mem⟩ := f.2
  let G : M.Sub (Unit ⊕ Unit) := ⟨Γ, hΓ⟩ ⊓ S.comap (selImpl R Sum.inl)
  have hG : ∀ x, x ∈ G.1 ↔ x (.inr ()) = f.1 (x (.inl ())) ∧ (fun _ : Unit => x (.inl ())) ∈ S.1 := fun x =>
    and_congr (mem x) Sub.comap_submodule_iff_order_on_submodules
  have left : G.map (selImpl R Sum.inl) = S := Sub.ext fun y => Sub.sel_iff.trans
    ⟨fun ⟨x, hx, e⟩ => e ▸ ((hG x).1 hx).2, fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), (hG _).2 ⟨rfl, hy⟩, rfl⟩⟩
  have right : G.map (selImpl R Sum.inr) = S.subRealValuedLattice f := Sub.ext fun y => Sub.sel_iff.trans
    ⟨fun ⟨x, hx, e⟩ => ⟨_, ((hG x).1 hx).2, e ▸ funext fun _ => ((hG x).1 hx).1.symm⟩,
      fun ⟨z, hz, e⟩ => ⟨Sum.elim z y, (hG _).2 ⟨(congrFun e ()).symm, hz⟩, rfl⟩⟩
  have zero : ∀ x ∈ G.1, x (.inl ()) = 0 → x = 0 := fun x hx h => funext fun
    | .inl () => h
    | .inr () => by rw [((hG x).1 hx).1, h, map_zero]; rfl
  have hSubEqLeBotIff : G ⊓ Sub.comap (selImpl R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (congrFun (Sub.sub_iff_s_identity.1 (Sub.comap_submodule_iff_order_on_submodules.1 hx.2)) ())
  have hSubEqLeBotIffDerivationIntermediateFieldCondition : G ⊓ Sub.comap (selImpl R Sum.inr) (⊥ : M.Sub Unit) = ⊥ := le_bot_iff.1 fun x hx =>
    zero x hx.1 (hf (((hG x).1 hx.1).1.symm.trans
      ((congrFun (Sub.sub_iff_s_identity.1 (Sub.comap_submodule_iff_order_on_submodules.1 hx.2)) ()).trans (map_zero f.1).symm)))
  have h₁ := rank_eq_rank_map_add_rank_inf_ker (selImpl R Sum.inl) G
  have h₂ := rank_eq_rank_map_add_rank_inf_ker (selImpl R Sum.inr) G
  rw [left, hSubEqLeBotIff] at h₁
  rw [right, hSubEqLeBotIffDerivationIntermediateFieldCondition] at h₂
  linarith

theorem isometry_iff_step {f : M.toSubmoduleSystem.subalgebraEnd} (hf : Function.Bijective f.1) : ∃ φ : M.F → M.F, Isometry φ ∧
    ∀ y, φ y = y ↔ ∀ a, (y.step a).DerivationIntermediateFieldCondition f.1 := by
  have top : Sub.subRealValuedLattice f (⊤ : M.Sub Unit) = ⊤ := top_le_iff.1 fun y _ => by
    obtain ⟨w, hw⟩ := hf.2 (y ())
    exact ⟨fun _ => w, trivial, funext fun _ => hw⟩
  have inf : ∀ A B : M.Sub Unit, Sub.subRealValuedLattice f (A ⊓ B) = A.subRealValuedLattice f ⊓ B.subRealValuedLattice f := fun A B =>
    Subtype.ext (Submodule.map_inf _ fun x y e => funext fun i => hf.1 (congrFun e i))
  let F : M.Sub Unit →o M.Sub Unit := ⟨Sub.subRealValuedLattice f, fun _ _ => Sub.monotone_l_le f⟩
  refine ⟨L2Filtration.mapRankPreserving F (sub_identity_derivation_intermediate_field_condition hf.1) top, Isometry.of_dist_eq (L2Filtration.dist_identity_bounded_step_filtrations F _ top inf), fun y => ⟨?_, ?_⟩⟩
  · intro h a x hx
    rw [← h]
    exact ⟨x, hx, rfl⟩
  · intro h
    refine L2Filtration.ext (funext fun a => eq_of_le_of_rank_ge ?_ (sub_identity_derivation_intermediate_field_condition hf.1 _).ge)
    rintro _ ⟨x, hx, rfl⟩
    exact h a x hx

section genClosure
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

theorem s_membership_derivation_intermediate_field_condition {S : M.Sub ι} (h : GeneratedBy 𝒰 ι S) : S ∈ M.genClosure 𝒰 ι := fun ε hε => ⟨S, h, by rwa [RealValuedLattice.value_eq_zero_directed_partial_sups]⟩

theorem s_membership_embeddings_and_limits {S : M.Sub ι} (h : ∀ ε > 0, ∃ T ∈ M.genClosure 𝒰 ι, RealValuedLattice.rankDistance S T < ε) : S ∈ M.genClosure 𝒰 ι := fun ε hε => by
  obtain ⟨T, hT, h₁⟩ := h _ (half_pos hε)
  obtain ⟨B, hB, h₂⟩ := hT _ (half_pos hε)
  exact ⟨B, hB, by linarith [RealValuedLattice.rel_triangle S T B]⟩

theorem imp_mono_subset (h : 𝒰 ⊆ 𝒰') : M.genClosure 𝒰 ι ⊆ M.genClosure 𝒰' ι := fun _ hS ε hε =>
  (hS ε hε).imp fun _ hB => ⟨hB.1.mono fun _ hU => .gen (h hU), hB.2⟩

variable {φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} (hφ : ∀ S : M.Sub ι, rank (M := N) (φ.app ι S) = rank S)
include hφ

theorem sub_app (S T : M.Sub ι) : RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι S) (φ.app ι T) ≤ RealValuedLattice.rankDistance S T :=
  RealValuedLattice.rank_distance_map_le (L := M.Sub ι) (L' := N.Sub ι) (fun _ _ => φ.mono) hφ S T

theorem app_membership_derivation_intermediate_field_condition (h : ∀ U ∈ 𝒰, φ.app Unit U ∈ 𝒱) {S : M.Sub ι} (hS : S ∈ M.genClosure 𝒰 ι) : φ.app ι S ∈ N.genClosure 𝒱 ι :=
  fun ε hε => (hS ε hε).elim fun B hB =>
    ⟨_, φ.matrix_ne_nat_abs (fun U hU => .gen (h U hU)) hB.1, (sub_app hφ S B).trans_lt hB.2⟩
end genClosure

theorem app_eq_s_derivation_intermediate_field_condition {𝒰 : Set (M.Sub Unit)} {φ : M.toSubmoduleSystem.Hom M.toSubmoduleSystem} (hφ : ∀ S : M.Sub ι, rank (φ.app ι S) = rank S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.genClosure 𝒰 ι) : φ.app ι S = S := by
  refine RealValuedLattice.eq_of_rel_add_rel_eq_zero (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.rank_distance_nonneg _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.app_identity_real_valued_lattice (ψ := Hom.idImpl _) h hB
  have h₁ := sub_app hφ S B
  have h₂ := RealValuedLattice.rel_triangle (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [RealValuedLattice.sup_comm_inf_comm_eq B S] at h₂
  linarith

section PairingsCancelOnSteps
variable {x x' : M.F} (h : L2Filtration.IsOpposite x x') (hm : x.firstMoment = 0)
include h hm

theorem sub_iff_gen_x_identity : ∃ E : Set M.toSubmoduleSystem.subalgebraEnd, (∀ e ∈ E, e * e = e) ∧
    ∀ S : M.Sub Unit, L2Filtration.PairingsCancelAt x x' S ↔ ∀ e ∈ E, S.DerivationIntermediateFieldCondition e.1 := by
  choose e he h₁ h₂ using icc_iff h
  refine ⟨{f | ∃ a ha, e a ha = f}, ?_, fun S => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact he a ha
  · rw [s_eq_step h hm]
    constructor
    · rintro hS _ ⟨a, ha, rfl⟩
      rw [← Sub.sub_iff_derivation_intermediate_field_condition (he a ha), h₁, h₂]
      exact hS a ha
    · intro hS a ha
      rw [← h₁ a ha, ← h₂ a ha]
      exact (Sub.sub_iff_derivation_intermediate_field_condition (he a ha) S).2 (hS _ ⟨a, ha, rfl⟩)

theorem sub_iff_closure_subset {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, L2Filtration.PairingsCancelAt x x' U) {S : M.Sub Unit}
    (hS : S ∈ M.genClosure 𝒰 Unit) : L2Filtration.PairingsCancelAt x x' S := by
  obtain ⟨E, -, hE⟩ := sub_iff_gen_x_identity h hm
  refine (is_closed_in_proof_prod_mk_left_hn x x').closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨B, hB, hd⟩ := hS (ε ^ 2) (by positivity)
  refine ⟨L2Filtration.ofLatticeElement B, (hE B).2 fun e he => hB.intermediate_field_algebraic_numbers fun U hU => (hE U).1 (h𝒰 U hU) e he, ?_⟩
  rw [← L2Filtration.dist_identity_deg_identity_top_identity_gt] at hd
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hd
end PairingsCancelOnSteps

theorem proj_in_proof_derivation_intermediate_field_condition {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {α : K} (h₀ : α ≠ 0) (h₁ : α ≠ 1) {n n' m m' y : M.F}
    (h : L2Filtration.IsOpposite n n') (hn : n.firstMoment = 0) (hm : L2Filtration.IsOpposite m m') (km : L2Filtration.PairingsCancelOnSteps n n' m) (idemInProof : L2Filtration.PairingsCancelOnSteps n n' m')
    (grpOverEqSpan : L2Filtration.PairingsCancelOnSteps n n' y) : L2Filtration.PairingsCancelOnSteps n n' (IsCompleteCAT0.proj {z | IdealIndRenameBindData m m' z} y) := by
  obtain ⟨E, idem, hE⟩ := sub_iff_gen_x_identity h hn
  refine fun a => (hE _).2 fun e he => ?_
  have eeImpl : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val (idem e he)) w
  let f : M.toSubmoduleSystem.subalgebraEnd := 1 + (α - 1) • e
  have hf : ∀ w, f.1 w = w + (α - 1) • e.1 w := fun _ => rfl
  have bij : Function.Bijective f.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun w => w + (α⁻¹ - 1) • e.1 w, fun w => ?_, fun w => ?_⟩ <;>
      simp only [hf, map_add, _root_.map_smul, eeImpl] <;> match_scalars <;> field_simp <;> ring
  have intermediate_field_algebraic_numbers : ∀ S : M.Sub Unit, S.DerivationIntermediateFieldCondition f.1 ↔ S.DerivationIntermediateFieldCondition e.1 := fun S => by
    refine ⟨fun hS x hx => ?_, fun hS x hx => S.1.add_mem hx (S.1.smul_mem (α - 1) (hS x hx))⟩
    convert S.1.smul_mem (α - 1)⁻¹ (S.1.sub_mem (hS x hx) hx) using 1
    funext i
    simp [hf, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h₁)]
  obtain ⟨φ, iso, fix⟩ := isometry_iff_step bij
  have comapBoundZeroLeOneLe : ∀ z, L2Filtration.PairingsCancelOnSteps n n' z → φ z = z := fun z hz =>
    (fix z).2 fun b => (intermediate_field_algebraic_numbers _).2 ((hE _).1 (hz b) e he)
  have zero : φ 0 = 0 := comapBoundZeroLeOneLe 0 ((h.s_eq_step 0).2 (eval_iff_prod_mk_left_hn n n'))
  have cc := is_closed_proj_identity hm
  have hp : IdealIndRenameBindData m m' (IsCompleteCAT0.proj {z | IdealIndRenameBindData m m' z} y) := IsCompleteCAT0.proj_membership cc y
  refine (intermediate_field_algebraic_numbers _).1 ((fix _).1 (IsCompleteCAT0.p_eq_proj cc ?_ ?_) a)
  · rwa [Set.mem_ofPred_eq, IdealIndRenameBindData, ← comapBoundZeroLeOneLe m km, ← comapBoundZeroLeOneLe m' idemInProof, matrix_identity_distance_under_scaling iso zero, matrix_identity_distance_under_scaling iso zero, comapBoundZeroLeOneLe m km,
      comapBoundZeroLeOneLe m' idemInProof]
  · nth_rw 1 [← comapBoundZeroLeOneLe y grpOverEqSpan]
    exact (iso.dist_eq _ _).le
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
