-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.GaussianRealReal
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagInfLe
import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.LeLengthAppendOfLengthEqZero

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagIioAeEqIicTheory

variable {C R J : Type}

def tagEtaleCoordinates (p : J → ℝ → C) : Tag (J × ℝ≥0) →o Tag C :=
  ⟨Tag.map fun t => p t.1 t.2, fun _ _ h => ⟨congrArg (fun t : J × ℝ≥0 => p t.1 t.2) h.1, h.2⟩⟩

theorem tag_identity_etale_coordinates (p : J → ℝ → C) (j : J) (y : ℝ≥0) (c : ℝ) : tagEtaleCoordinates p ⟨(j, y), c⟩ = ⟨p j y, c⟩ := rfl

private theorem low_identity_comap_submodule [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R) :
    ρ.low (fun _ : Unit => k) = ρ.K k := by simp [PreorderSubMonotoneTagData.low]

theorem pull_identity_etale_coordinates {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) (pc : J → ℝ → C) (pr : J → ℝ → R) (j₀ j : J) (c b : ℝ) :
    (ρ.pull (tagEtaleCoordinates pc) (tagEtaleCoordinates pr)).aevalEqRange ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b =
      ρ.aevalEqRange ⟨pr j₀ 0, 0⟩ (pc j) c b := by
  have heightConjectureIffRootEtaleCoordinates : {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} =
      {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨pc j y.toNNReal, c - y * b⟩ ⊔ ρ.K ⟨pr j₀ 0, 0⟩} :=
    Set.ext fun A => exists_congr fun y => and_congr_right fun hy => by rw [Real.coe_toNNReal y hy]
  have ballContinuousAt := ρ.is_glb_eq_mul ⟨pr j₀ 0, 0⟩ (pc j) c b
  rw [heightConjectureIffRootEtaleCoordinates] at ballContinuousAt
  exact (PreorderSubMonotoneTagData.is_glb_eq_mul _ _ _ _ _).unique ballContinuousAt

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def etaleCoordinatesTaggedFunctionalRealization (ξ : J → E) (j : J) (y : ℝ) : E := y • ξ j

structure EtaleCoordinates (r : CardMonoCondition C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (c₀ : C) (r₀ : R) (r' : CardMonoCondition E E) (ξ : J → E) :
    Prop where
  tagBelowKillAckMembershipKillData : TagMatrixIccData r'
  hc : ∀ j, pc j 0 = c₀
  hr : ∀ j, pr j 0 = r₀
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (J × ℝ≥0)) (a : ι → Tag (J × ℝ≥0))
    (m : Matrix κ ι ℚ), r.N (tagEtaleCoordinates pr ∘ b) (tagEtaleCoordinates pc ∘ a) m =
      r'.N (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ) ∘ b) (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ) ∘ a) m

variable {r : CardMonoCondition C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {c₀ : C} {r₀ : R} {r' : CardMonoCondition E E} {ξ : J → E}

def ReadCondition (pc : J → ℝ → C) (pr : J → ℝ → R) (ξ : J → E) (j₀ : J) (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r')
    (A : ρ.Sub Unit) (A' : ρ'.Sub Unit) : Prop :=
  PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases (ρ.pull (tagEtaleCoordinates pc) (tagEtaleCoordinates pr)) (ρ'.pull (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ)) (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) Unit A A'

namespace EtaleCoordinates
variable (h : EtaleCoordinates r pc pr c₀ r₀ r' ξ)
include h

theorem ack_membership_eq_exp (j j' : J) {y y' : ℝ} (hy : 0 ≤ y) (hy' : 0 ≤ y') (c d : ℝ) :
    r.ackMembership ⟨pr j' y', d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + ‖y • ξ j - y' • ξ j'‖ ^ 2 / 2) :=
  (congrArg NNReal.toReal
    (h.agree (fun _ : Unit => ⟨(j', .mk y' hy'), d⟩) (fun _ : Unit => ⟨(j, .mk y hy), c⟩) 1)).trans
    (h.tagBelowKillAckMembershipKillData.ack_membership_eq_exp _ _ c d)

theorem matrix_eq_mul_below_kill_ack_membership_kill_data (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixConvexHullPerimeters (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      expMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun _ : Unit => ⟨(j, 0), 0⟩)
    (fun o : Bool => if o then ⟨(j, .mk y hy), β⟩ else ⟨(j, 0), β'⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tagEtaleCoordinates _), tag_identity_etale_coordinates, etaleCoordinatesTaggedFunctionalRealization, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.tagBelowKillAckMembershipKillData.matrix_eq_mul_below_kill_ack_membership_kill_data _ β β')

theorem matrix_eq_mul_tagged_functional_realization (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.matrixConvexHullPerimeters (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      expMax ‖y • ξ j‖ β β' := by
  have := h.agree (fun o : Bool => if o then ⟨(j, .mk y hy), -β⟩ else ⟨(j, 0), -β'⟩)
    (fun _ : Unit => ⟨(j, 0), 0⟩) fun _ _ => 1
  simp only [Function.comp_def, apply_ite (tagEtaleCoordinates _), tag_identity_etale_coordinates, etaleCoordinatesTaggedFunctionalRealization, NNReal.coe_zero, zero_smul, h.hc, h.hr,
    NNReal.coe_mk] at this
  exact (congrArg NNReal.toReal this).trans (h.tagBelowKillAckMembershipKillData.matrix_eq_mul_tagged_functional_realization _ β β')

variable (j₀ : J) (ρ : PreorderSubMonotoneTagData r) (ρ' : PreorderSubMonotoneTagData r')

theorem ideal_identity_reindex {j₀ : J} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit}
    (hA : ReadCondition pc pr ξ j₀ ρ ρ' A A') (hB : ReadCondition pc pr ξ j₀ ρ ρ' B B') : ρ.M.rel A B = ρ'.M.rel A' B' := by
  have := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.ideal_identity_reindex (c := 1) (fun b a m => (h.agree b a m).symm.trans (one_mul _).symm) hA hB
  rw [ENNReal.coe_one, one_mul] at this
  exact this.symm

private theorem read_condition_tag {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Tag (J × ℝ≥0)) (b : κ → Tag (J × ℝ≥0)) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.high (tagEtaleCoordinates pc ∘ a) ⊓ ρ.low (tagEtaleCoordinates pr ∘ b) ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.high (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ) ∘ a) ⊓ ρ'.low (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ) ∘ b) ⊔ ρ'.K ⟨0, 0⟩) := by
  have word := IsModularLatticeSupLeSupRightTheory.low_in_proof_tag_inf_le (ρ.pull (tagEtaleCoordinates pc) (tagEtaleCoordinates pr)) (ρ'.pull (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ)) (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ)))
    (fun _ : Unit => ⟨(j₀, 0), 0⟩) a b
  rw [low_identity_comap_submodule, low_identity_comap_submodule] at word
  rw [← h.hr j₀, ← zero_smul ℝ (ξ j₀)]
  exact word

theorem read_condition_read_condition : ReadCondition pc pr ξ j₀ ρ ρ' (ρ.K ⟨r₀, 0⟩) (ρ'.K ⟨0, 0⟩) := by
  simpa [PreorderSubMonotoneTagData.high] using h.read_condition_tag j₀ ρ ρ' (Empty.elim : Empty → _) (Empty.elim : Empty → _)

theorem read_condition_etale_coordinates_tagged_functional_realization (j : J) {y : ℝ} (hy : 0 ≤ y) (c : ℝ) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.U ⟨pc j y, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ'.U ⟨y • ξ j, c⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, tag_identity_etale_coordinates, etaleCoordinatesTaggedFunctionalRealization] using
    h.read_condition_tag j₀ ρ ρ' (fun _ : Unit => ⟨(j, .mk y hy), c⟩) (Empty.elim : Empty → _)

theorem read_condition_etale_coordinates (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, d⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      (ρ'.U ⟨0, c⟩ ⊓ ρ'.K ⟨y • ξ j, d⟩ ⊔ ρ'.K ⟨0, 0⟩) := by
  simpa [PreorderSubMonotoneTagData.high, PreorderSubMonotoneTagData.low, tag_identity_etale_coordinates, etaleCoordinatesTaggedFunctionalRealization, h.hc] using
    h.read_condition_tag j₀ ρ ρ' (fun _ : Unit => ⟨(j, 0), c⟩) fun _ : Unit => ⟨(j, .mk y hy), d⟩

theorem read_condition_tagged_functional_realization (j : J) (c b : ℝ) :
    ReadCondition pc pr ξ j₀ ρ ρ' (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ'.zMemRange (ξ j) b ⟨0, c⟩) := by
  have cut := (ρ.pull (tagEtaleCoordinates pc) (tagEtaleCoordinates pr)).read_gt (ρ'.pull (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ)) (tagEtaleCoordinates (etaleCoordinatesTaggedFunctionalRealization ξ)))
    ⟨(j₀, 0), 0⟩ (fun y => (j, y.toNNReal)) c b
  have e : etaleCoordinatesTaggedFunctionalRealization ξ j = mvPolynomialEqLam 0 (ξ j) := funext fun y => (zero_add _).symm
  rwa [pull_identity_etale_coordinates, pull_identity_etale_coordinates, h.hr, e, etaleCoordinatesTaggedFunctionalRealization, zero_smul] at cut

theorem read_condition_sup_etale_coordinates {α : Type} (B : Finset α) {A : α → ρ.Sub Unit} {A' : α → ρ'.Sub Unit}
    (hA : ∀ b, ReadCondition pc pr ξ j₀ ρ ρ' (A b) (A' b)) :
    ReadCondition pc pr ξ j₀ ρ ρ' (B.sup A ⊔ ρ.K ⟨r₀, 0⟩) (B.sup A' ⊔ ρ'.K ⟨0, 0⟩) := by
  induction B using Finset.cons_induction with
  | empty => simpa only [sup_empty, bot_sup_eq] using h.read_condition_read_condition j₀ ρ ρ'
  | cons b B _ ih =>
    rw [sup_cons, sup_cons, sup_assoc, sup_assoc]
    exact PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.sup (hA b) ih

theorem rel_eq_enn_real_aeval_eq_range (j : J) (c b : ℝ) : ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianRealRealTaggedFunctionalRealization ‖ξ j‖ b) := by
  obtain ⟨ρ'⟩ := r'.hcols_matrix
  rw [h.ideal_identity_reindex (h.read_condition_tagged_functional_realization j ρ ρ' j c b) (h.read_condition_read_condition j ρ ρ'), h.tagBelowKillAckMembershipKillData.rel_eq_enn_real_z_mem_range, h.tagBelowKillAckMembershipKillData.rel_eq_enn_real_gaussian_real_real,
    ENNReal.ofReal_mul (Real.exp_pos c).le]

theorem rel_eq_enn_real_below_kill_ack_membership_kill_data (j j' : J) {p q s : ℝ} (hp : p ^ 2 = ‖ξ j‖ ^ 2) (hq : p * q = inner ℝ (ξ j) (ξ j'))
    (hs : q ^ 2 + s ^ 2 = ‖ξ j'‖ ^ 2) (a b : ℝ) :
    ρ.M.rel (ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.aevalEqRange ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (bivariateGaussianTail p q s a b) := by
  obtain ⟨ρ'⟩ := r'.hcols_matrix
  exact (h.ideal_identity_reindex (PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.inf (h.read_condition_tagged_functional_realization j ρ ρ' j 0 a) (h.read_condition_tagged_functional_realization j ρ ρ' j' 0 b)) (h.read_condition_read_condition j ρ ρ')).trans
    (h.tagBelowKillAckMembershipKillData.rel_eq_enn_real_tagged_functional_realization ρ' _ _ hp hq hs a b)

theorem rel_bound_below_kill_ack_membership_kill_data (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨ρ'⟩ := r'.hcols_matrix
  obtain ⟨B, hB⟩ := h.tagBelowKillAckMembershipKillData.rel_bound_z_mem_range ρ' (y • ξ j) c hε
  refine ⟨B.image (· / y), (ρ.M.rel_bound_enn_real (le_sup_left (b := ρ.K ⟨r₀, 0⟩)) _).trans ?_⟩
  rw [h.ideal_identity_reindex (h.read_condition_etale_coordinates_tagged_functional_realization j ρ ρ' j hy.le c) (h.read_condition_sup_etale_coordinates j ρ ρ' _ fun b => h.read_condition_tagged_functional_realization j ρ ρ' j (c + y * b) b),
    sup_image]
  refine (IciInnerProductSpaceTheory.rel_bound_matrix_unfold _ _ _).trans ?_
  rw [ρ'.M.rel_eq_zero_of_le le_sup_right, add_zero]
  convert hB using 4
  funext b
  rw [Function.comp_apply, ← IciInnerProductSpaceTheory.pow_identity_s_sup_bound ρ' (ξ j) hy, mul_div_cancel₀ b hy.ne']

theorem at_top_gt_etale_coordinates (j : J) (c : ℝ) {b b' : ℝ} (hb : b < b') :
    ρ.M.CondSuccCondition atTop (fun y : ℝ => ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ ⊔ ρ.K ⟨r₀, 0⟩)
      fun _ => ρ.aevalEqRange ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨ρ'⟩ := r'.hcols_matrix
  have is_open_mem_target := MeasuredSubmoduleSystem.CondSuccCondition.deg_bound_in_proof (h.tagBelowKillAckMembershipKillData.tendsto_gt_rel_z_mem_range ρ' (ξ j) c hb)
    (.lam_in_proof_left_mem_icc_dist_comm (.of_forall fun _ => IciInnerProductSpaceTheory.le_sup_right_le ρ' (ξ j) b ⟨0, c⟩))
  refine is_open_mem_target.congr' ((eventually_ge_atTop 0).mono fun y hy => ?_)
  exact (h.ideal_identity_reindex (h.read_condition_etale_coordinates j ρ ρ' j hy c _) (h.read_condition_tagged_functional_realization j ρ ρ' j c b)).symm

end EtaleCoordinates
end ArithmeticProofFramework.FlatRealization.TagIioAeEqIicTheory
