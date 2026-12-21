-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.FibreNofun

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma flat_gt {D i u m : ℕ} {p : AddMonoidAlgebraData} {X X' A : Type} [Fintype A] {f : X → SubmoduleAddMonoidAlgebraFrame} {f' : X → A → SubmoduleAddMonoidAlgebraFrame}
    {n : X → A → Bool → ℕ} (h : FilterExpConditionFibreNofun D i p u m f f' n) (r : X' → X) :
    FilterExpConditionFibreNofun D i p u m (fun x => f (r x)) (fun x => f' (r x)) fun x => n (r x) := fun x => h (r x)

lemma le_trans_add_le_add_left {p : AddMonoidAlgebraData} {h u u' σ : ℕ} (H : p.SignIdentityWittVectorCondition h u σ) (e : u' ≤ u) : p.SignIdentityWittVectorCondition h u' σ :=
  ⟨le_trans (by omega) H.1, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _) H.2⟩

lemma card_identity_flat_condition (A B : Type) [Fintype A] [Fintype B] : card (A → B) = card B ^ card A := by
  convert Fintype.card_fun (α := A) (β := B)

def FlatCondition {ValuationSubringValuationCondition A : Type} [Fintype ValuationSubringValuationCondition] (n : A → Bool → ℕ) (σ : ℕ) (a : ValuationSubringValuationCondition → A) : Prop := ∀ c, ∑ t, n (a t) c ≤ σ

lemma frame_in_proof_flat_condition {frameInProof : Frame} {h i c u m m' σ : ℕ} {p : AddMonoidAlgebraData} {Z AddSubgroupMatrixWIdentityData ValuationSubringValuationCondition X A₁ A₂ : Type} [Fintype Z] [Fintype AddSubgroupMatrixWIdentityData]
    [Fintype ValuationSubringValuationCondition] [Fintype A₁] [Fintype A₂] {f : X → SubmoduleAddMonoidAlgebraFrame} {F₁ : X → A₁ → SubmoduleAddMonoidAlgebraFrame} {G : X × A₁ → A₂ → SubmoduleAddMonoidAlgebraFrame}
    {n₁ : A₁ → Bool → ℕ} {n₂ : A₂ → Bool → ℕ} (E₁ : FilterExpConditionFibreNofun frameInProof.D i p u m f F₁ fun _ => n₁)
    (E₂ : FilterExpConditionFibreNofun frameInProof.D (i + 1) p u m (fun z : X × A₁ => F₁ z.1 z.2) G fun _ => n₂) (hF : frameInProof.Flat i (i + 2) h)
    (hA : card A₁ ≤ 2 ^ m') (hc : c + card ValuationSubringValuationCondition * (m' + m + u * (p.m + 2)) + frameInProof.s ≤ h)
    (hp : p.SignIdentityWittVectorCondition h (card ValuationSubringValuationCondition * u) σ) (ρ : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData → ValuationSubringValuationCondition → X) :
    SubmoduleSpanConditionNormFlags frameInProof h i 2 c (fun z a b => ∏ t, f (ρ (z, a, b) t)) fun z a b => ∑ y₁ : ValuationSubringValuationCondition → A₁, ∑ y₂ : ValuationSubringValuationCondition → A₂,
      adjoinEqTop (FlatCondition n₁ σ y₁ ∧ FlatCondition n₂ σ y₂) * ∏ t, G (ρ (z, a, b) t, y₁ t) (y₂ t) := by
  have hc' : c + (card ValuationSubringValuationCondition * m' + card ValuationSubringValuationCondition * m) + card ValuationSubringValuationCondition * u * (p.m + 2) + frameInProof.s ≤ h := by
    rw [mul_add, mul_add, ← mul_assoc] at hc; omega
  have hcoordEach : frameInProof.Flat i (i + 1) h := hF.intermediate_field_gt le_rfl (by omega) (by omega)
  have NumberFieldLamCondition : frameInProof.Flat (i + 1) (i + 1 + 1) h := hF.intermediate_field_gt (by omega) (by omega) le_rfl
  have R₁ := (FilterExpConditionFibreNofun.inl_mem_inr fun t : ValuationSubringValuationCondition => flat_gt E₁ fun x => ρ x t).rw (h := h) (c := c) hcoordEach (by omega) hp
  have hn : ∀ _ : Z × AddSubgroupMatrixWIdentityData × AddSubgroupMatrixWIdentityData, ∑ y₁ : ValuationSubringValuationCondition → A₁, idealEqLog frameInProof.D (adjoinEqTop (FlatCondition n₁ σ y₁)) ≤ 2 ^ (card ValuationSubringValuationCondition * m') := fun _ => by
    refine (sum_le_card_nsmul _ _ 1 fun _ _ => one_bound_add_monoid_algebra_sign_type _).trans ?_
    rw [card_univ, card_identity_flat_condition, nsmul_one, mul_comm, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hA _
  have R₂ := ((FilterExpConditionFibreNofun.inl_mem_inr fun t : ValuationSubringValuationCondition => flat_gt E₂ fun x : ValuationSubringValuationCondition → X × A₁ => x t).comap_algebra_map
    (fun _ y₁ => adjoinEqTop (FlatCondition n₁ σ y₁)) (fun x y₁ t => (ρ x t, y₁ t)) (fun _ _ => (SignTypeExactsCondition.adjoin_eq_top _).ep_impl) hn).rw
    (h := h) (c := c) NumberFieldLamCondition hc' hp
  refine (R₁.trans R₂).congr (fun _ _ _ => rfl) fun z a b => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => ?_
  rw [← mul_assoc, mul_identity_tactic_sign_type, and_comm]
  rfl

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
