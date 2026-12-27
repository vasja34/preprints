-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ValuationConditionGt
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ActFind

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

abbrev SnocLast (submoduleSubmonoidEnd Kv : Type) := (Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv
abbrev arithmeticActionImpl {submoduleSubmonoidEnd Kv : Type} : SnocLast submoduleSubmonoidEnd Kv := .inl (.inl true)

section
variable {J P V submoduleSubmonoidEnd Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma sum_eq_single_mul_eq_zero_of_left_eq (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : existsMatrixFull S ν v (ν i) = v i := by
  rw [existsMatrixFull, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (value_eq_zero_convex_hull_perimeters fun o => n (h o.1 hi o.2)) _,
    one_identity_equivalence_loc ⟨hi, rfl⟩, one_mul]

lemma value_eq_zero_arithmetic_action {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : existsMatrixFull S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (value_eq_zero_convex_hull_perimeters fun o => h ⟨i, o⟩) _

lemma one_identity_sparse_compaction {x : P × SnocLast submoduleSubmonoidEnd Kv → F} (h : ∀ i, x (i, arithmeticActionImpl) ≠ 1) : prImpl x = 1 :=
  one_identity_equivalence_loc ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma arithmetic_action_prod_identity_gt (x : J × SnocLast submoduleSubmonoidEnd Kv → F) (hS : ∀ i, S i = x (i, arithmeticActionImpl)) (h : Set.InjOn ν {i | S i = 1}) :
    prImpl (fun p : P × SnocLast submoduleSubmonoidEnd Kv => existsMatrixFull S ν (fun i => x (i, p.2)) p.1) = prImpl x := by
  have q : ∀ i, x (i, arithmeticActionImpl) = 1 → ∀ c, existsMatrixFull S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => sum_eq_single_mul_eq_zero_of_left_eq h ((hS i).trans m) _
  refine (prod_identity_deduction (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((value_eq_zero_arithmetic_action (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma prod_identity_arithmetic_action [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → SubmoduleAddMonoidAlgebraFrame) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => existsMatrixFull S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => value_eq_zero_arithmetic_action (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (sum_eq_single_mul_eq_zero_of_left_eq h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma submodule_identity_arithmetic_action : ∃ c, ∀ (a j k κ : ℕ) (J submoduleSubmonoidEnd Kv : Type) [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × SnocLast submoduleSubmonoidEnd Kv → F) → J₁ × SnocLast submoduleSubmonoidEnd Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)) → prImpl (Y x) = prImpl x) ∧
      SubmoduleCard (c * (j + 1) ^ 2 * 2 ^ j * a * (card submoduleSubmonoidEnd + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => adjoinEqTop (MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)))) (Y x) := by
  obtain ⟨c, H⟩ := is_integral_to_subring
  refine ⟨60 * c + 300, fun a j k κ J submoduleSubmonoidEnd Kv _ _ _ hJImpl hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, c3Impl⟩ := H J (SnocLast submoduleSubmonoidEnd Kv) i (2 ^ κ * a) (κ + k) (hJImpl.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if MvPolynomialSubringCondition a κ (wt fun i => x (i, arithmeticActionImpl)) then
    existsMatrixFull (fun i => x (i, arithmeticActionImpl)) (ν fun i => x (i, arithmeticActionImpl)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact arithmetic_action_prod_identity_gt x (fun _ => rfl) (c2 _ h.le)
  have fl : CompCondition fun x : J × SnocLast submoduleSubmonoidEnd Kv ⊕ Unit ⊕ J₁ × SnocLast submoduleSubmonoidEnd Kv → F => x (.inr (.inl ())) := .exists_arithmetic_abelian_heights _
  refine ((submodule_gt_act_act_find (act := fun x i => x (.inl (i, arithmeticActionImpl))) (fun _ => .exists_arithmetic_abelian_heights _) fl hJImpl hk hκ).mul (submodule_identity_sum_fin_eq_sum_range_extend_injective fl
    (submodule_gt_ring c3Impl (Sum.elim (fun i => .inl (i, arithmeticActionImpl)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (submodule_gt_lie_subalgebra_lie_span (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .exists_arithmetic_abelian_heights _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (SnocLast submoduleSubmonoidEnd Kv) = 2 + card submoduleSubmonoidEnd + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have hCardEqGcongr : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card submoduleSubmonoidEnd + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card submoduleSubmonoidEnd + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card submoduleSubmonoidEnd + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card submoduleSubmonoidEnd + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card submoduleSubmonoidEnd + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul hCardEqGcongr (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card submoduleSubmonoidEnd + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [submodule_in_proof_sum_fin_eq_sum_range_extend_injective, mul_identity_tactic_sign_type]
    refine propext_exacts_eq ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, p_iff]
    by_cases q : MvPolynomialSubringCondition a κ (wt fun i => x (.inl (i, arithmeticActionImpl)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, existsMatrixFull]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
