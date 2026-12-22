-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

def withBotRecBotCoe (x : L2Filtration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem bot_eq_top (x : L2Filtration L) : x.withBotRecBotCoe ⊥ = ⊤ := rfl
@[simp] theorem step_identity_with_bot_sup_image (x : L2Filtration L) (a : ℝ) : x.withBotRecBotCoe a = x.step a := rfl
theorem antitone_in_proof_with_bot_sup_image (x : L2Filtration L) : Antitone x.withBotRecBotCoe := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def mvPolynomialEqLam (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem bot_eq_univ : mvPolynomialEqLam ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem ici_identity_with_bot_sup_image (a : ℝ) : mvPolynomialEqLam a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem max_eq_inter (a b : WithBot ℝ) : mvPolynomialEqLam (max a b) = mvPolynomialEqLam a ∩ mvPolynomialEqLam b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurable_set_in_proof_l2_filtrations (a : WithBot ℝ) : MeasurableSet (mvPolynomialEqLam a) := by
  induction a <;> simp

abbrev DepDistCondition := WithBot ℝ × WithBot ℝ
def dist_bound_mul_mem_of_real (p : DepDistCondition) : Set (ℝ × ℝ) := mvPolynomialEqLam p.1 ×ˢ mvPolynomialEqLam p.2
def dist_bound_pull_eq_sum (x y : L2Filtration L) (p : DepDistCondition) : L := x.withBotRecBotCoe p.1 ⊓ y.withBotRecBotCoe p.2

theorem measurable_set_dist_bound (p : DepDistCondition) : MeasurableSet (dist_bound_mul_mem_of_real p) := (measurable_set_in_proof_l2_filtrations _).prod (measurable_set_in_proof_l2_filtrations _)
theorem dist_bound_identity_with_bot_sup_image (p q : DepDistCondition) : dist_bound_mul_mem_of_real (p ⊔ q) = dist_bound_mul_mem_of_real p ∩ dist_bound_mul_mem_of_real q := by
  rw [dist_bound_mul_mem_of_real, dist_bound_mul_mem_of_real, dist_bound_mul_mem_of_real, prod_inter_prod, ← max_eq_inter, ← max_eq_inter]; rfl
theorem real_eq_dist_bound (x y : L2Filtration L) (p : DepDistCondition) : (jointRankMeasure x y).real (dist_bound_mul_mem_of_real p) = val (dist_bound_pull_eq_sum x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [dist_bound_mul_mem_of_real, dist_bound_pull_eq_sum, bot_eq_univ, ici_identity_with_bot_sup_image, bot_eq_top, step_identity_with_bot_sup_image, inf_top_eq,
    top_inf_eq, joint_rank_measure_ici_prod_ici, measure_eq_step_mem_lp_gt_measure, measure_eq_step_l2_filtrations]
  rw [univ_prod_univ, measure_identity_mem_lp_gt_measure, totalRank]

theorem sup_identity_with_bot_sup_image (x y : L2Filtration L) (s t : Finset DepDistCondition) :
    s.sup (dist_bound_pull_eq_sum x y) ⊓ t.sup (dist_bound_pull_eq_sum x y) = (s ×ˢ t).sup fun q => dist_bound_pull_eq_sum x y (q.1 ⊔ q.2) :=
  sup_identity_directed_partial_sups x.antitone_in_proof_with_bot_sup_image y.antitone_in_proof_with_bot_sup_image s t

theorem sup_eq_measure (x y : L2Filtration L) {J : Type*} (s : Finset J) (p : J → DepDistCondition) :
    val (s.sup fun j => dist_bound_pull_eq_sum x y (p j)) = (jointRankMeasure x y).real (⋃ j ∈ s, dist_bound_mul_mem_of_real (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => dist_bound_pull_eq_sum x y (p i)) ⊓ dist_bound_pull_eq_sum x y (p j) = s.sup fun i => dist_bound_pull_eq_sum x y (p i ⊔ p j) := by
      have := sup_identity_with_bot_sup_image x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, dist_bound_mul_mem_of_real (p i)) ∩ dist_bound_mul_mem_of_real (p j) = ⋃ i ∈ s, dist_bound_mul_mem_of_real (p i ⊔ p j) := by
      simp only [dist_bound_identity_with_bot_sup_image, iUnion_inter]
    have h₁ := RealValuedLattice.val_sup_add_val_inf (s.sup fun i => dist_bound_pull_eq_sum x y (p i)) (dist_bound_pull_eq_sum x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := ⋃ i ∈ s, dist_bound_mul_mem_of_real (p i)) (measurable_set_dist_bound (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← real_eq_dist_bound] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def DepTauCardDepData (x y : L2Filtration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset DepDistCondition, U = s.sup (dist_bound_pull_eq_sum x y) ∧ A = ⋃ p ∈ s, dist_bound_mul_mem_of_real p

namespace DepTauCardDepData
variable {x y : L2Filtration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem number_field_eq_one : DepTauCardDepData x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem dist_bound_with_bot_sup_image (p : DepDistCondition) : DepTauCardDepData x y (dist_bound_pull_eq_sum x y p) (dist_bound_mul_mem_of_real p) := ⟨{p}, by simp, by simp⟩
theorem top : DepTauCardDepData x y ⊤ univ := by simpa [dist_bound_pull_eq_sum, dist_bound_mul_mem_of_real] using dist_bound_with_bot_sup_image (x := x) (y := y) (⊥, ⊥)
theorem submodule_eq_top (h : DepTauCardDepData x y U A) (h' : DepTauCardDepData x y V B) : DepTauCardDepData x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem degree_of_le_n (h : DepTauCardDepData x y U A) (h' : DepTauCardDepData x y V B) : DepTauCardDepData x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [sup_identity_with_bot_sup_image, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [dist_bound_identity_with_bot_sup_image, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem aeval_eq_c (h : DepTauCardDepData x y U A) : val U = (jointRankMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact sup_eq_measure x y s id
theorem measurable_set_in_proof_with_bot_sup_image (h : DepTauCardDepData x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurable_set_dist_bound p
theorem z_mod_iff (h : DepTauCardDepData x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : L2Filtration L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.withBotRecBotCoe a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end DepTauCardDepData

end L2Filtration
end ArithmeticProofFramework
