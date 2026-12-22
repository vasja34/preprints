-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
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
attribute [local instance] Val.aevalEqZeroSValid

def singleSparseCompaction {l : ℕ} (L : Finset (Fin l)) (s : BinaryVector l) : BinaryVector l := ∑ i ∈ L, Pi.single i (s i)

lemma single_eq_s_single {l : ℕ} (s : BinaryVector l) : singleSparseCompaction univ s = s := univ_sum_single s

lemma submodule_gt_single {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BinaryVector l} {u : (ι → F) → BinaryVector l × Q → F} {v : (ι → F) → K → F},
      (∀ i, CompCondition (s · i)) → (∀ p, CompCondition (u · p)) → (∀ k, CompCondition (v · k)) →
      HasSubmoduleBound (129 * #L * card (BinaryVector l × Q) + card K) fun x =>
        adjoinEqTop (∀ k, v x k = u x ((r k).1 + singleSparseCompaction L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu hvImpl
    refine (submodule_gt fun k => submodule_gt_arg_comp (hvImpl k) (hu (r k)) (hvImpl k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [singleSparseCompaction]
  | insert i L hi ih =>
    intro ι s u v hs hu hvImpl
    have cardBoundLabelSpaceGeometry : HasSubmoduleBound (card (BinaryVector l × Q) * 128) fun x : ι ⊕ BinaryVector l × Q → F => adjoinEqTop (∀ p : BinaryVector l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine submodule_in_proof_const (submodule_gt fun p : BinaryVector l × Q => submodule_gt_sum_fin_eq_sum_range_extend_injective (.exists_arithmetic_abelian_heights (.inr p)) ((hs i).support_eq_algebra_map .inl) ((hu p).support_eq_algebra_map .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).support_eq_algebra_map .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases a_identity_sparse_compaction (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have sum_mem_submodule_fin_inf := ih (ι := ι ⊕ BinaryVector l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).support_eq_algebra_map .inl) (fun _ => .exists_arithmetic_abelian_heights _)
      fun k => (hvImpl k).support_eq_algebra_map .inl
    refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host cardBoundLabelSpaceGeometry sum_mem_submodule_fin_inf) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, singleSparseCompaction, sum_insert hi, add_comm (Pi.single i (s x i) : BinaryVector l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma submodule_gt_add_single {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) {s : (ι → F) → BinaryVector l}
    {u : (ι → F) → BinaryVector l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, CompCondition (s · i)) (hu : ∀ p, CompCondition (u · p))
    (hvImpl : ∀ k, CompCondition (v · k)) :
    HasSubmoduleBound (129 * l * card (BinaryVector l × Q) + card K) fun x => adjoinEqTop (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [single_eq_s_single, card_univ, Fintype.card_fin] using submodule_gt_single r univ hs hu hvImpl

lemma inl_gt_single {l T : ℕ} (τ : BinaryVector l → BinaryVector T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BinaryVector l × Q) :
    SubalgebraVal (card (BinaryVector l × Q) + ((129 * l * card (BinaryVector l × Q) + card (BinaryVector l × Q)) +
      (129 * l * card (BinaryVector l × Q) + card K))) fun z : BinaryVector T → Fin l ⊕ BinaryVector l × Q ⊕ K → F =>
      adjoinEqTop (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have hZModIdentitySingle := submodule_gt_add_single (ι := BinaryVector T × ((Fin l ⊕ BinaryVector l × Q ⊕ K) ⊕ BinaryVector l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _
  have hZModIdentitySparseCompaction := submodule_gt_add_single (ι := BinaryVector T × ((Fin l ⊕ BinaryVector l × Q ⊕ K) ⊕ BinaryVector l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .exists_arithmetic_abelian_heights _
  refine submodule_arg (elim_gt_arg_tag (prod_gt_arg_tag (submodule_gt_host hZModIdentitySingle hZModIdentitySparseCompaction))) le_rfl fun z => ?_
  simp only [prod_identity, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem inr_gt_single {T' l T : ℕ} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Q : Type) [Fintype Q] (S : BinaryVector l → Prop) :
    ArgCondition (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BinaryVector T → BinaryVector l × Q ⊕ Q × {j // S j} → F =>
      adjoinEqTop (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (BinaryVector l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    submodule_arg (inl_gt_single (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => propext_exacts_eq ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (BinaryVector l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (BinaryVector l × Q))]
  have two : ∀ a b : BinaryVector l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have vIdentitySingle : ∀ a b : BinaryVector l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, vIdentitySingle, Subtype.forall]

end
end ArithmeticProofFramework.DyadicCycleBound
