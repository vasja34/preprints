-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace CardNatAbsCondition

lemma submodule_gt_count {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, CompCondition (a · i)) (hb : ∀ i, CompCondition (b · i)) : HasSubmoduleBound (m + n) fun x => adjoinEqTop (normedFieldEqNorm (a x) = normedFieldEqNorm (b x)) := by
  refine (submodule_gt_lie_subalgebra_lie_span (const_gt (w := m + n) ha) (const_gt (w := m + n) hb)).mono (by simp) fun x => propext_exacts_eq ?_
  rw [← injective_in_proof.eq_iff, sum_fin_eq_sum_range_sum_subset_eq (Nat.le_add_right m n), sum_fin_eq_sum_range_sum_subset_eq (Nat.le_add_left n m)]

omit V in
lemma sum_lt_pow_count {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, normedFieldEqNorm (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, normedFieldEqNorm (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (pow_strict_bound _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma sum_identity_count {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma ncard_le_pow {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, CompCondition (a · j i)) → (∀ i, CompCondition (o · i)) →
      HasSubmoduleBound s fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j ∈ S, normedFieldEqNorm (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (submodule_gt_count (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [sum_identity]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (submodule_gt_count ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := sum_identity_count (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (submodule_gt_sparse_compaction (w := v + n) (v := fun x b => ∑ j ∈ H b, normedFieldEqNorm (a x j))
      (p := fun x c => normedFieldEqNorm (o x) = c true + c false) (fun x b => sum_lt_pow_count (hH b) _)
      (submodule_gt fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).support_eq_algebra_map Sum.inl) fun i => CompCondition.exists_arithmetic_abelian_heights _)
      (submodule_in_proof_const (submodule_gt_add (v + (n + 1)) (a := fun x => mv_polynomial_identity_sign_type_acc _ fun i => x (.inr (true, i)))
        (b := fun x => mv_polynomial_identity_sign_type_acc _ fun i => x (.inr (false, i))) (const_gt fun _ => CompCondition.exists_arithmetic_abelian_heights _) (const_gt fun _ => CompCondition.exists_arithmetic_abelian_heights _)
        (fun i => (ho i).support_eq_algebra_map Sum.inl) (CompCondition.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [sum_fin_eq_sum_range_sum_subset_eq hw, ZMod.val_zero, add_zero]

omit V in
lemma dist_strict_bound (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self 2 h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma submodule_gt_sum_count {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, CompCondition (a · j i))
    (ho : ∀ i, CompCondition (o · i)) :
    HasSubmoduleBound (45 * (card J * (v + 1)) + w) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j, normedFieldEqNorm (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (submodule_gt_count (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [sum_identity]
  obtain ⟨n, h1, h2⟩ := dist_strict_bound (card J)
  obtain ⟨s, hs, ht⟩ := ncard_le_pow (J := J) (v := v) n
  refine (submodule_gt_sparse_compaction (G := Unit) (w := v + n) (v := fun x _ => ∑ j, normedFieldEqNorm (a x j))
    (p := fun x c => normedFieldEqNorm (o x) = c ()) (fun x _ => sum_lt_pow_count h1 _)
    (submodule_gt fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).support_eq_algebra_map Sum.inl) fun i => CompCondition.exists_arithmetic_abelian_heights _)
    (submodule_gt_count (fun i => (ho i).support_eq_algebra_map Sum.inl) fun i => CompCondition.exists_arithmetic_abelian_heights (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma sum_identity_to_ring_hom_eq_finrank (a : J → F) : wt a = ∑ j, normedFieldEqNorm fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases a_identity_sparse_compaction (a j) with e | e <;> simp [e, sum_identity, ZMod.val_one]

omit V [Nonempty ι] in
lemma e_nn_real_le_mul (a : J → F) : wt a ≤ card J := card_le_univ _

lemma count_impl {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, CompCondition (a · j))
    (ho : ∀ i, CompCondition (o · i)) : HasSubmoduleBound (90 * card J + w) fun x => adjoinEqTop (normedFieldEqNorm (o x) = wt (a x)) :=
  (submodule_gt_sum_count (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [sum_identity_to_ring_hom_eq_finrank]

def prevImplCount {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma iff_prev {n N : ℕ} (o : Fin n → F) : (∀ j, o j = adjoinEqTop (j.1 < N)) ↔
    (∀ j, o j = 1 → o (prevImplCount j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [iff_a_identity]
  have key : (∀ j, o j = 1 → o (prevImplCount j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (e_nn_real_le_mul o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (prevImplCount j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma submodule_gt_support_eq_algebra_map {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, CompCondition (a · i))
    (ho : ∀ i, CompCondition (o · i)) : HasSubmoduleBound (200 * (n + w + 1)) fun x => adjoinEqTop (∀ j, o x j = adjoinEqTop (j.1 < normedFieldEqNorm (a x))) := by
  have c : ∀ t, CompCondition fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have ho' := fun j => (ho j).support_eq_algebra_map (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := const_gt (w := n + w) fun j => (ha j).support_eq_algebra_map (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host (count_impl ho' fun i => c (some i))
    (submoduleSubmoduleGtSlotsIdle.submodule_gt_const (n + w) (fun i => c (some i)) ha' (CompCondition.const 0) (c none)))
    (submodule_gt_host (submodule_gt fun j => submodule_gt_arg_comp (ho' j) (ho' (prevImplCount j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (submodule_gt_host (submoduleSubmoduleGtSlotsIdle.submodule_gt_const (n + w) (fun i => c (some i)) ha' (CompCondition.const 1) (CompCondition.const 1))
      (submodule_gt fun j => submodule_gt_arg_comp (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (adjoinEqTop (wt (o x) < normedFieldEqNorm (a x))) (valuationLeOne (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((e_nn_real_le_mul _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, sum_fin_eq_sum_range_sum_subset_eq (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, iff_prev]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [iff_a_identity.2 (h.1 ▸ h.2), congrFun (a_identity_sum_fin_eq_sum_range_extend_injective h.1) i]
  · rintro rfl
    simp only [Option.elim, k_identity hlt, p_iff, and_self]
  · rintro rfl
    simp only [Option.elim, k_identity hlt, p_iff, imp_forall_iff]

end CardNatAbsCondition
end
end ArithmeticProofFramework.DyadicCycleBound
