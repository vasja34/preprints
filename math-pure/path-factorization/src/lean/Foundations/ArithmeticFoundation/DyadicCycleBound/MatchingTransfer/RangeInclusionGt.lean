-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.InlInr

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

variable {x w D i s s' : ℕ} {J submoduleSubmonoidEnd T T' ι : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype T']
  {A : MatrixAddSubgroup x w} {IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w} (etaleLam : submoduleSubmonoidEnd ↪ T) (em : IntermediateFieldMatrix x ↪ Fin w) (e : (Option (DEqAdd x) ⊕ IntermediateFieldFinInf x) ⊕ T ↪ T')

lemma submodule_gt_range_inclusion_gt (r : Bool × AddSubgroupInProof x w → ι) : HasSubmoduleBound (x * w) fun z : ι → F => submoduleActInrCondition fun q => z (r q) := by
  simpa [submoduleActInrCondition] using submodule_gt fun k : AddSubgroupInProof x w => submodule_gt_arg_comp (.exists_arithmetic_abelian_heights (r (false, k))) (.exists_arithmetic_abelian_heights (r (true, k))) (.exists_arithmetic_abelian_heights (r (true, k)))
    fun a b _ => a = b

lemma submodule_card_range_inclusion_gt (hA : ∀ b, HasSubmoduleBound s (A b)) (c : Bool ⊕ submoduleSubmonoidEnd → ι) (u : MatrixMatchingTransfer x w → ι) (σ : SubmoduleElimComp x w → ι) (y : AddSubgroupInProof x w → ι)
    (t : Bool × AddSubgroupInProof x w → ι) : HasSubmoduleBound (200 * (s + x * w + card (MatrixMatchingTransfer x w) + card (SubmoduleElimComp x w))) fun z : ι → F =>
      existsMatrixTrace A (fun k => z (c k)) (fun k => z (u k)) (fun k => z (σ k)) (fun k => z (y k)) fun k => z (t k) := by
  have : Nonempty ι := ⟨c (.inl true)⟩
  have a : ∀ b, HasSubmoduleBound s fun z : ι → F => A b (Sum.elim (fun k => z (u k))
      (Sum.elim (Sum.elim (fun k => z (y k)) fun k => z (σ k)) fun k => z (t k))) := fun b =>
    (hA b).comp (by rintro (_ | (_ | _) | _) <;> exact .exists_arithmetic_abelian_heights _)
  exact submodule_in_proof_arg_comp (submodule_identity_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights _) (submodule_identity_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights _) (a _) ((a _).mul (submodule_gt_range_inclusion_gt t)))
    ((submodule_gt_host (submodule_gt_lie_subalgebra_lie_span (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _) (submodule_gt_lie_subalgebra_lie_span (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _)).mul (submodule_gt_range_inclusion_gt t)))
    (by omega)

lemma submodule_gt_matching_transfer {Q : Type} [Fintype Q] (f : Q → ι) {g : (ι → F) → Q → F}
    (h : ∀ q, (∀ z, g z q = 0) ∨ ∃ a b, ∀ z, g z q = z a * z b) :
    HasSubmoduleBound (card Q) fun z => adjoinEqTop ((fun q => z (f q)) = g z) := by
  refine (submodule_gt (s := 1) (p := fun q z => z (f q) = g z q) fun q => ?_).mono (by simp)
    fun z => propext_exacts_eq funext_iff.symm
  rcases h q with h | ⟨a, b, h⟩ <;> simp only [h]
  exacts [submodule_gt_arg_comp (.exists_arithmetic_abelian_heights (f q)) (.exists_arithmetic_abelian_heights (f q)) (.exists_arithmetic_abelian_heights (f q)) fun a _ _ => a = 0,
    submodule_gt_arg_comp (.exists_arithmetic_abelian_heights (f q)) (.exists_arithmetic_abelian_heights a) (.exists_arithmetic_abelian_heights b) fun a b c => a = b * c]

lemma submodule_card_matching_transfer (hA : ∀ b, HasSubmoduleBound s (A b)) (hL : ∀ κ, HasSubmoduleBound s' (IsOpenIsConnectedCondition κ)) :
    HasSubmoduleBound (card (Bool × DualNumber J x) + (card (Bool × DualNumber J x) +
      (card J * (200 * (s + x * w + card (MatrixMatchingTransfer x w) + card (SubmoduleElimComp x w))) + card (IntermediateFieldFinInf x) * s'))) (pImpl A IsOpenIsConnectedCondition) := by
  refine (submodule_gt_matching_transfer _ ?_).mul ((submodule_gt_matching_transfer (ι := AddSubgroupInlInr J submoduleSubmonoidEnd T x w) (fun q => .inl (.inr (.inr q))) ?_).mul
    ((submodule_gt_prod fun j => submodule_card_range_inclusion_gt (ι := AddSubgroupInlInr J submoduleSubmonoidEnd T x w) hA (fun k => .inl (.inl (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inl k))))
      (fun k => .inl (.inr (.inl (j, .inr k)))) (fun k => .inl (.inl (.inl (j, .inr k))))
      fun q => .inl (.inl (.inr (q.1, j, q.2)))).mul (submodule_gt_prod fun κ : IntermediateFieldFinInf x => (hL κ.2).comp ?_)))
  · rintro ⟨b, j | r⟩
    exacts [.inl fun _ => rfl, .inr ⟨_, _, fun _ => rfl⟩]
  · rintro ⟨b, j | r⟩
    exacts [.inr ⟨_, _, fun _ => rfl⟩, .inl fun _ => rfl]
  · rintro ((⟨_, (_ | _) | _⟩ | _) | _) <;> exact .exists_arithmetic_abelian_heights _

lemma add_le_card_range_inclusion_gt (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s))
    (hL : ∀ κ y, CoeffSupportCondition (i + 1) (i + 1 + 1) (IsOpenIsConnectedCondition κ y) ∧ idealEqLog D (IsOpenIsConnectedCondition κ y) ≤ 2 ^ s') (z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F) :
    CoeffSupportCondition i (i + 2) (pImpl A IsOpenIsConnectedCondition z) ∧ idealEqLog D (pImpl A IsOpenIsConnectedCondition z) ≤ 2 ^ (card J * (2 * s) + card (IntermediateFieldFinInf x) * s') := by
  refine ⟨(SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul ((SignTypeExactsCondition.adjoin_eq_top _).ep_impl.mul (((polynomial_le_card_range_renaming_add_subgroup_condition hA _ _).1.mono le_rfl (by omega)).mul
    (CoeffSupportCondition.inl_mem_inr fun κ _ => (hL ..).1.mono (by omega) le_rfl))), ?_⟩
  rw [pImpl, mul_comm, submoduleInlInr, mul_comm (adjoinEqTop _), pow_add]
  exact mul_le_r_range_renaming_add_subgroup_condition (mul_le_r_range_renaming_add_subgroup_condition (mul_le_card.trans (mul_le_mul (polynomial_le_card_range_renaming_add_subgroup_condition hA _ _).2 (prod_le_card_slots_idle fun κ => (hL ..).2)
    (value_nonneg ..) (by positivity))) _) _

lemma range_inclusion_gt (q : IdealInlInr J x × ((Bool ⊕ T') ⊕ Fin w)) : CompCondition fun z : AddSubgroupInlInr J submoduleSubmonoidEnd T x w → F => rangeInclusion etaleLam em e z q := by
  have : Nonempty (AddSubgroupInlInr J submoduleSubmonoidEnd T x w) := ⟨.inl (.inl (.inl (q.1.elim (·.2) (·.2.1), .inl (.inl true))))⟩
  refine det_bound_gt e _ ?_ q
  rintro ⟨⟨_ | r, j⟩ | κ, ((_ | _) | t) | t⟩ <;> first
    | exact .exists_arithmetic_abelian_heights _
    | exact CompCondition.dite_true_dite_false_gt (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
