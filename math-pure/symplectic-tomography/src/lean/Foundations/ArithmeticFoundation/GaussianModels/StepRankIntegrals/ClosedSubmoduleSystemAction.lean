-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeRank
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IsometricDirectSums
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

namespace ClosedSubmoduleSystem

structure Action (T : ClosedSubmoduleSystem) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  inf_comap : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.comap t) = app g S ⊓ (app g B).comap t
  directSum : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.directSum B) = (app g S).directSum (app g B)
  scale : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.scale t S) = T.scale t (app g S)

namespace Action
variable {T : ClosedSubmoduleSystem} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem app_eq_s (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem app_eq_s_closed_submodule_system_action (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem valuation_iff_comap (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.rel_eq_zero_of_le h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.rel_eq_zero_of_le h))⟩
theorem degree_of_le_n (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [SubmoduleSystem.Sub.comap_one] using a.inf_comap g 1 S hS S' hS'
theorem number_field_eq_one (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [SubmoduleSystem.Sub.matrix_eq_bot] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem rel_identity_closed_submodule_system_action (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ h_ss_identity_mem S hS, a.o]
theorem rel_identity_log_index (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ h_ss_identity_mem, a.o]
theorem app_membership (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.L_le_C ι hS
  rw [rel_iff (a.mem g S hC), a.rel_identity_closed_submodule_system_action g hC]
  exact (T.fin S hS).2
theorem integral_identity (g : Γ) (hS : S ∈ T.L ι) : T.toLatticeSystem.logIndex (a.app g S) = T.toLatticeSystem.logIndex S := by
  rw [LatticeSystem.logIndex, LatticeSystem.logIndex, a.rel_identity_closed_submodule_system_action g (T.L_le_C ι hS), a.rel_identity_log_index g (T.L_le_C ι hS)]
theorem app_identity_sub_eq_app (g : Γ) (t : ℝ) : a.app g (T.scale t (T.o.pow ι)) = T.scale t (T.o.pow ι) := by rw [a.scale g t _ h_ss_identity_mem, a.o]
theorem app_identity_closed_submodule_system_action (g : Γ) (h : T.IsPure S) : T.IsPure (a.app g S) ∧ T.localRank (a.app g S) = T.localRank S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.valuation_iff_comap g h.1 h_ss_identity_mem).2 h.2.1
  · rw [← a.app_identity_sub_eq_app g t, ← a.degree_of_le_n g h.1 (T.scale_mem_C t _ h_ss_identity_mem), h.2.2 t ht, a.scale g t S h.1]
  · rw [localRank, localRank, ← a.rel g S h.1 _ (T.scale_mem_C 1 _ h_ss_identity_mem), a.app_identity_sub_eq_app]
private theorem inr_bound_le_app (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.pureHull (a.app g S) ≤ a.app g (T.pureHull S) :=
  let ⟨p, le, _⟩ := inr_bound_bound hS ho
  pure_hull_le (a.mem g S hS) (a.app_identity_closed_submodule_system_action g p).1 ((a.valuation_iff_comap g hS p.1).2 le)
theorem pure_hull (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.pureHull S) = T.pureHull (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.valuation_iff_comap g hS h_ss_identity_mem).2 ho
  have mem := (inr_bound_bound (a.mem g S hS) ho').1.1
  have back := a.inr_bound_le_app g⁻¹ (a.mem g S hS) ho'
  rw [a.app_eq_s g hS, ← a.valuation_iff_comap g (inr_bound_bound hS ho).1.1 (a.mem _ _ mem), a.app_eq_s_closed_submodule_system_action g mem] at back
  exact le_antisymm back (a.inr_bound_le_app g hS ho)
theorem app_in_proof_closed_submodule_system_action (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.SubConditionClosedSubmoduleSystem s S) :
    T.SubConditionClosedSubmoduleSystem (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.valuation_iff_comap g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.app_eq_s_closed_submodule_system_action g hB, a.valuation_iff_comap g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.valuation_iff_comap g hB' (hs A hA)).1 ?_
  rw [a.app_eq_s_closed_submodule_system_action g hB]
  exact low _ ⟨A, hA, rfl⟩

def hasLineDerivAtGtAdd (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.app_membership g A.2⟩
theorem subtype_integral_identity_eq (g : Γ) (A B : T.L Unit) : a.hasLineDerivAtGtAdd g (A ⊓ B) = a.hasLineDerivAtGtAdd g A ⊓ a.hasLineDerivAtGtAdd g B :=
  Subtype.ext (a.degree_of_le_n g (T.L_le_C _ A.2) (T.L_le_C _ B.2))
theorem integral_identity_shift_eq (g : Γ) (A : T.L Unit) : val (a.hasLineDerivAtGtAdd g A) = val A := a.integral_identity g A.2
theorem shift_identity_closed_submodule_system_action (g : Γ) (s : ℝ) (A : T.L Unit) : a.hasLineDerivAtGtAdd g (ShiftLattice.shift s A) = ShiftLattice.shift s (a.hasLineDerivAtGtAdd g A) := by
  have e : ∀ B : T.L Unit, (ShiftLattice.shift s B).1 = T.scale (-s) B.1 := fun B => by rw [T.scale_eq_shift_neg, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.scale g _ _ (T.L_le_C _ A.2)).trans (e (a.hasLineDerivAtGtAdd g A)).symm))
theorem base_identity_closed_submodule_system_action (g : Γ) : a.hasLineDerivAtGtAdd g ShiftLattice.base = ShiftLattice.base := Subtype.ext (a.o g Unit)
theorem shift_bound_closed_submodule_system_action (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.hasLineDerivAtGtAdd g n.pt ≤ ShiftLattice.shift s (a.hasLineDerivAtGtAdd g n.pt) :=
  (L2Point.chainInfEqLeft _ (a.subtype_integral_identity_eq g) (a.integral_identity_shift_eq g) (a.shift_identity_closed_submodule_system_action g) (a.base_identity_closed_submodule_system_action g) n).chain s hs
theorem integrable_on_gt_rel_step_rank_integrals (g : Γ) (n : T.X) : IntegrableOn
    (fun r => RealValuedLattice.rel (a.hasLineDerivAtGtAdd g n.pt) (ShiftLattice.shift r ShiftLattice.base)) (Set.Ioi 0) :=
  (L2Point.chainInfEqLeft _ (a.subtype_integral_identity_eq g) (a.integral_identity_shift_eq g) (a.shift_identity_closed_submodule_system_action g) (a.base_identity_closed_submodule_system_action g) n).integrableOn_rel_pt_shift_base
theorem integrable_on_gt_rel_closed_submodule_system_action (g : Γ) (n : T.X) : IntegrableOn
    (fun r => RealValuedLattice.rel ShiftLattice.base (ShiftLattice.shift r (a.hasLineDerivAtGtAdd g n.pt))) (Set.Ioi 0) :=
  (L2Point.chainInfEqLeft _ (a.subtype_integral_identity_eq g) (a.integral_identity_shift_eq g) (a.shift_identity_closed_submodule_system_action g) (a.base_identity_closed_submodule_system_action g) n).integrableOn_rel_base_shift_pt
def shiftBoundSubtype (g : Γ) (n : T.X) : T.X := ⟨a.hasLineDerivAtGtAdd g n.pt, a.shift_bound_closed_submodule_system_action g n, a.integrable_on_gt_rel_step_rank_integrals g n, a.integrable_on_gt_rel_closed_submodule_system_action g n⟩
theorem n_identity_closed_submodule_system_action (n : T.X) : a.shiftBoundSubtype 1 n = n := L2Point.ext (Subtype.ext (a.one _ (T.L_le_C _ n.pt.2)))
theorem mul_identity_closed_submodule_system_action (g h : Γ) (n : T.X) : a.shiftBoundSubtype (g * h) n = a.shiftBoundSubtype g (a.shiftBoundSubtype h n) :=
  L2Point.ext (Subtype.ext (a.mul g h _ (T.L_le_C _ n.pt.2)))
theorem isometry_in_proof_closed_submodule_system_action (g : Γ) : Isometry (a.shiftBoundSubtype g) :=
  L2Point.isometry_in_proof_isometry _ (a.subtype_integral_identity_eq g) (a.integral_identity_shift_eq g) (a.shift_identity_closed_submodule_system_action g) (a.base_identity_closed_submodule_system_action g)
theorem base_identity_mul_action_eq (g : Γ) : a.shiftBoundSubtype g L2Point.o = L2Point.o := L2Point.ext (a.base_identity_closed_submodule_system_action g)
def mulActionInProof : MulAction Γ T.X where
  smul := a.shiftBoundSubtype
  one_smul := a.n_identity_closed_submodule_system_action
  mul_smul := a.mul_identity_closed_submodule_system_action
theorem exists_to_fun_inv_fun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBoundSubtype g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.shiftBoundSubtype g
      invFun := a.shiftBoundSubtype g⁻¹
      left_inv := fun n => by rw [← mul_identity_closed_submodule_system_action, inv_mul_cancel, n_identity_closed_submodule_system_action]
      right_inv := fun n => by rw [← mul_identity_closed_submodule_system_action, mul_inv_cancel, n_identity_closed_submodule_system_action]
      isometry_toFun := a.isometry_in_proof_closed_submodule_system_action g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mul_identity_closed_submodule_system_action g h), fun _ _ => rfl⟩
end Action

theorem sub_eq_app (T : ClosedSubmoduleSystem) {A : Type} (U : A → T.Sub Unit) (gen : T.toLatticeSystem.GeneralPositionImpl U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (integralIdentity : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), ValuationSubringFintyCondition v →
      T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (ψ g (α i))) = T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.scale t (U α) ∧ ∀ g, U (ψ g α') = T.scale t (U (ψ g α))) :
    ∃ a : T.Action Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, IsomTendstoInvNatNhdsZeroTheory.SymMapSymSymMapData U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (GenDirectSumSubmodulesMatrixSubCases.integral_identity_identity_sub_eq_app T.toLatticeSystem T.toLatticeSystem U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α hvImpl => by rw [NNReal.coe_one, one_mul]; exact integralIdentity g v α hvImpl) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have hSubClosedSubmoduleSystemAction : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .refl_impl gen hS
  have hSSub : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ h) S S' →
      IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ g) S' S'' → IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).s_in_proof h₁ h₂
  have g_eq_inl : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, IsomTendstoInvNatNhdsZeroTheory.SubInfinitePlaceBasicTagCases U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).dite_eq_left_isometric_direct_sums hS'
    have h₂ := (c g).dite_eq_left_isometric_direct_sums h₁.right
    have h := hSSub g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).isomorphic_impl h (hSubClosedSubmoduleSystemAction hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).eNNRealIdentity
    mem := fun g _ _ _ hS => ((c g).dite_eq_left_isometric_direct_sums hS).right
    one := fun _ hS => (c 1).isomorphic_eq (hSubClosedSubmoduleSystemAction hS)
    mul := fun g h _ _ _ hS =>
      (c _).isomorphic_eq (hSSub g h ((c h).dite_eq_left_isometric_direct_sums hS) ((c g).dite_eq_left_isometric_direct_sums ((c h).dite_eq_left_isometric_direct_sums hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).ideal_identity_reindex ((c g).dite_eq_left_isometric_direct_sums hS) ((c g).dite_eq_left_isometric_direct_sums hS')
    o := fun g _ _ => (c g).isomorphic_eq (c g).subtype_in_proof
    sup := fun g _ _ _ hS _ hS' => (c g).isomorphic_eq (((c g).dite_eq_left_isometric_direct_sums hS).submodule_eq_top ((c g).dite_eq_left_isometric_direct_sums hS'))
    map := fun g _ _ _ _ t _ hS => (c g).isomorphic_eq ((c g).base_mem t ((c g).dite_eq_left_isometric_direct_sums hS))
    inf_comap := fun g _ _ _ _ t _ hS _ hB =>
      (c g).isomorphic_eq ((c g).comap_submodule_isometric_direct_sums (g_eq_inl g) t ((c g).dite_eq_left_isometric_direct_sums hS) ((c g).dite_eq_left_isometric_direct_sums hB))
    directSum := fun g _ _ _ _ _ hS _ hB => (c g).isomorphic_eq (((c g).dite_eq_left_isometric_direct_sums hS).specialize_direct_sum ((c g).dite_eq_left_isometric_direct_sums hB))
    scale := fun g t _ _ _ hS => (c g).isomorphic_eq ((c g).sub_identity_isometric_direct_sums t ((c g).dite_eq_left_isometric_direct_sums hS)) },
    fun g α => (c g).isomorphic_eq ((c g).gen_mem α)⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework
