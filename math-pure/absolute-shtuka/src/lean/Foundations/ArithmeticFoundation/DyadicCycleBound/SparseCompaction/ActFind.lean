-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

def finrank_bound_sparse_compaction (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def MvPolynomialSubringCondition (a κ n : ℕ) : Prop := finrank_bound_sparse_compaction a κ ≤ n ∧ n < finrank_bound_sparse_compaction a (κ + 1)

variable {a j k n κ w : ℕ}

lemma MvPolynomialSubringCondition.le (h : MvPolynomialSubringCondition a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma exists_finrank_bound_lt_succ_of_le (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), MvPolynomialSubringCondition a κ n := by
  have ex : ∃ κ, n < finrank_bound_sparse_compaction a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show finrank_bound_sparse_compaction a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma finrank_le_factorial (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : finrank_bound_sparse_compaction a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma sum_identity_to_ring_hom_eq_finrank (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma pow_le_mul_act_find {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (adjoinEqTop (MvPolynomialSubringCondition a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [sum_identity_to_ring_hom_eq_finrank S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (p_iff.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma submodule_gt_act_sparse_compaction {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, CompCondition (act · i)) (ho : CompCondition o)
    (hJImpl : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    HasSubmoduleBound (20 * (card J + 1) * (w + 1)) fun x => adjoinEqTop (o x = adjoinEqTop (wt (act x) < n)) := by
  have v : ∀ t, CompCondition fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have hc : ∀ (p : J → Prop) t, normedFieldEqNorm (valuationLeOne (w + 1) (add_bound_sum_product_formulas p t)) = add_bound_sum_product_formulas p t := fun p t =>
    k_identity ((card_le_univ _).trans_lt hJImpl)
  have hw : ∀ x, wt (act x) = add_bound_sum_product_formulas (act x · = 1) (card J) := fun x => by rw [add_bound_identity, wt]; congr
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_add_bound (fun j => (ha j).support_eq_algebra_map Sum.inl) fun t k => v (t, k))
    (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const (w + 1) (fun k => v (.last _, k)) (fun k => CompCondition.const (valuationLeOne (w + 1) n k))
      (CompCondition.const 0) (ho.support_eq_algebra_map Sum.inl))) (fun x p => valuationLeOne (w + 1) (add_bound_sum_product_formulas (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, k_identity hn, iff_a_identity, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (injective_in_proof ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma submodule_gt_act_act_find {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, CompCondition (act · i)) (ho : CompCondition o)
    (hJImpl : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    HasSubmoduleBound (50 * (card J + 1) * (j + k + 2)) fun x => adjoinEqTop (o x = adjoinEqTop (MvPolynomialSubringCondition a κ (wt (act x)))) := by
  have v : ∀ t, CompCondition fun x : ι ⊕ Bool → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le hJImpl) (finrank_le_factorial (κ := j + 1) le_rfl hk)
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host
    (submodule_gt_act_sparse_compaction (fun i => (ha i).support_eq_algebra_map Sum.inl) (v false) hJ' (finrank_le_factorial (κ := κ) (by omega) hk))
    (submodule_gt_act_sparse_compaction (fun i => (ha i).support_eq_algebra_map Sum.inl) (v true) hJ' (finrank_le_factorial (κ := κ + 1) (by omega) hk)))
    (submodule_gt_arg_comp (ho.support_eq_algebra_map Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => adjoinEqTop (wt (act x) < finrank_bound_sparse_compaction a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, iff_a_identity, ne_eq, p_iff, p_iff, not_lt, MvPolynomialSubringCondition]

end

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
