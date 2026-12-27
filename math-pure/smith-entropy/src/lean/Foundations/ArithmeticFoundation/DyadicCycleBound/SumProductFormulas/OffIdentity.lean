-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma submodule_gt_omega [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (c : ℕ) :
    HasSubmoduleBound (5 * w + 1) fun x => adjoinEqTop (normedFieldEqNorm (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · refine submodule_in_proof_const (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w ha (fun i => CompCondition.const (valuationLeOne w c i)) (CompCondition.const 0) (CompCondition.const 1)) fun x => ?_
    simp [k_identity hc]
  · exact submodule_in_proof_const one_gt fun x => one_identity_equivalence_loc ((pow_strict_bound _).trans_le (not_lt.1 hc))

lemma submodule_gt_off_identity [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (c : ℕ) :
    HasSubmoduleBound (5 * w + 1) fun x => adjoinEqTop (c ≤ normedFieldEqNorm (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine submodule_in_proof_const (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w ha (fun i => CompCondition.const (valuationLeOne w c i)) (CompCondition.const 0) (CompCondition.const 0)) fun x => ?_
    simp [k_identity hc]
  · refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_gt_arg_comp (CompCondition.const 0) (CompCondition.const 0) (CompCondition.const 0) fun _ _ _ => False) (by omega))
      fun x => propext_exacts_eq (iff_false_intro fun h => hc (h.trans_lt (pow_strict_bound _)))

lemma submodule_gt_off [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (h off H : ℕ) :
    HasSubmoduleBound (10 * w + 2) fun x => adjoinEqTop (off < h + normedFieldEqNorm (a x) ∧ h + normedFieldEqNorm (a x) ≤ H + off) :=
  (submodule_gt_host (submodule_gt_off_identity ha (off + 1 - h)) (submodule_gt_omega ha (H + off + 1 - h))).mono (by omega)
    fun x => propext_exacts_eq (by omega)

omit [Val] in
lemma submodule_identity_off_identity (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → z k = 0) : SubmoduleAddMonoidAlgebraFrame) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (adjoinEqTop (adjoinEqTop (k < m) = (0 : F) → y = 0) : SubmoduleAddMonoidAlgebraFrame) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_identity_cond_false fun (k : Fin n) (y : F) => (adjoinEqTop (adjoinEqTop (k.1 < m) = (0 : F) → y = 0) : SubmoduleAddMonoidAlgebraFrame)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : SubmoduleAddMonoidAlgebraFrame) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma submodule_gt_min [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, CompCondition (a · i)) (n : ℕ) :
    HasSubmoduleBound (1003 * (n + w + 1)) fun x => 2 ^ min n (normedFieldEqNorm (a x)) := by
  have submodule_gt_support_eq_algebra_map := submodule_gt_sum_product_formulas (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).support_eq_algebra_map Sum.inl)
    fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have free := submodule_card (ι := ι ⊕ Fin n) (B := Fin n) (submodule_gt_prod fun k : Fin n =>
    submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (.inl (.inr k))) (CompCondition.exists_arithmetic_abelian_heights (.inr k)) (CompCondition.exists_arithmetic_abelian_heights (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (submodule_card (submodule_gt_support_eq_algebra_map.mul free)).mono (by simp; omega) fun x => ?_
  rw [← submodule_identity_off_identity, ← sum_identity_bool (fun k : Fin n => (adjoinEqTop (k.1 < normedFieldEqNorm (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (adjoinEqTop (o k = 0 → z k = 0) : SubmoduleAddMonoidAlgebraFrame)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (propext_exacts_eq funext_iff.symm)

omit [Val] in
lemma nat_add_eq_pow (z : Fin (T + w) → F) : normedFieldEqNorm (fun k => z (Fin.natAdd T k)) = normedFieldEqNorm z / 2 ^ T := by
  have e : normedFieldEqNorm z = normedFieldEqNorm (fun k => z (Fin.castAdd w k)) + 2 ^ T * normedFieldEqNorm fun k => z (Fin.natAdd T k) := by
    simp only [sum_identity, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (pow_strict_bound _), zero_add]

lemma min_identity_off_identity [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, CompCondition (a · i))
    (hd : ∀ i, CompCondition (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → SubmoduleAddMonoidAlgebraFrame, HasSubmoduleBound (1100 * (n + T + w + 1)) f ∧
      ∀ x, normedFieldEqNorm (a x) ≤ off → f x = 2 ^ min n ((off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, CompCondition fun x : ι ⊕ B → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have addBoundSumProductFormulas := submodule_gt_add (T + w) (ι := ι ⊕ B) (a := fun _ => valuationLeOne (T + w) off)
    (b := fun x => mv_polynomial_identity_sign_type_acc (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => CompCondition.const _) (const_gt fun i => (hd i).support_eq_algebra_map Sum.inl) (fun _ => v _) (CompCondition.const 0)
  have addBoundOffIdentity := submodule_gt_add (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => mv_polynomial_identity_sign_type_acc (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (const_gt fun i => (ha i).support_eq_algebra_map Sum.inl) (fun _ => v _) (CompCondition.const 0)
  have pow := submodule_gt_min (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, submodule_in_proof_arg_comp (submodule_card ((submodule_gt_host addBoundSumProductFormulas addBoundOffIdentity).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have factorialBound : off + normedFieldEqNorm (ad x) < 2 ^ (T + w) := by
    have := pow_strict_bound (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => valuationLeOne (T + w) (cond t.1 (off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) (off + normedFieldEqNorm (ad x))) t.2
  have h0 : normedFieldEqNorm (fun k => b₀ (false, k)) = off + normedFieldEqNorm (ad x) := k_identity factorialBound
  have h1 : normedFieldEqNorm (fun k => b₀ (true, k)) = off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x) :=
    k_identity (k := off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, sum_fin_eq_sum_range_sum_subset_eq (Nat.le_add_right T w), sum_fin_eq_sum_range_sum_subset_eq (Nat.le_add_left w T),
    k_identity (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← nat_add_eq_pow, ← sum_identity_bool b₀ fun b => (2 : SubmoduleAddMonoidAlgebraFrame) ^ min n (normedFieldEqNorm fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (propext_exacts_eq ?_)
  change normedFieldEqNorm (fun k => b (false, k)) = off + normedFieldEqNorm (ad x) ∧
    normedFieldEqNorm (fun k => b (false, k)) = normedFieldEqNorm (fun k => b (true, k)) + normedFieldEqNorm (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (a_identity_sum_fin_eq_sum_range_extend_injective h.1) k
    · exact congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (show normedFieldEqNorm (fun k => b (true, k)) = off - normedFieldEqNorm (a x) + normedFieldEqNorm (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma range_eq_q {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma min_eq_q {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : BinaryVector T, min n ((q + normedFieldEqNorm g) / 2 ^ T) = q := by
  have h : ∀ g : BinaryVector T, min n ((q + normedFieldEqNorm g) / 2 ^ T) = (q + normedFieldEqNorm g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := pow_strict_bound g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (range_eq_q (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma off_identity [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, CompCondition (a · i))
    (hd : ∀ i, CompCondition (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame, SubalgebraVal (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, normedFieldEqNorm (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := min_identity_off_identity ha hd n hoff
  refine ⟨_, matrix_in_proof_add_bound.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [min_eq_q (by omega)]

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
