-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType
import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.CastSuccCharTwo

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [V : Val]
variable {ι κ I : Type} {s s' α α' T D lo hi x : ℕ}

lemma MatrixOverCondition.filter_le_b (f : MatrixOverCondition) (hV : V.SubringLamCondition D lo hi) (v) : idealEqLog D (f.ev v) ≤ 2 := by
  rcases f with f | c
  · exact (SignTypeExactsCondition.coe _).filter_le_b.trans one_le_two
  · simp only [MatrixOverCondition.ev, Sum.elim_inr]
    split_ifs
    exacts [mono_bound ((hV _).2.2 _), by simp]
lemma MatrixOverCondition.ep_impl (f : MatrixOverCondition) (hV : V.SubringLamCondition D lo hi) (v) : CoeffSupportCondition lo hi (f.ev v) := by
  rcases f with f | c
  · exact (SignTypeExactsCondition.coe _).ep_impl
  · simp only [MatrixOverCondition.ev, Sum.elim_inr]
    split_ifs
    exacts [mono_in_proof_add_monoid_algebra_sign_type _ (hV _).1 (hV _).2.1, SignTypeExactsCondition.ack_membership.ep_impl]

lemma HasSubmoduleBound.filter_le_b {Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Φ) (hV : V.SubringLamCondition D lo hi) (x) : idealEqLog D (Φ x) ≤ 2 ^ (2 * s) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  have term : ∀ a : A → F, idealEqLog D (∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)) ≤ 2 ^ s := fun a =>
    calc _ ≤ _ := prod_bound ..
      _ ≤ ∏ _c : C, (2 : ℝ) := prod_le_prod₀ (fun _ _ => value_nonneg ..) fun c _ => (rel c).filter_le_b hV _
      _ ≤ 2 ^ s := by rw [prod_const, card_univ]; exact pow_le_pow_right₀ one_le_two h2
  rw [h3]
  calc _ ≤ _ := sum_bound_sum_product_formulas ..
    _ ≤ ∑ _a : A → F, (2 : ℝ) ^ s := sum_le_sum fun a _ => term a
    _ = 2 ^ card A * 2 ^ s := by simp
    _ ≤ 2 ^ s * 2 ^ s := by gcongr; exact one_le_two
    _ = _ := by rw [← pow_add, two_mul]
lemma HasSubmoduleBound.ep_impl {Φ : (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Φ) (hV : V.SubringLamCondition D lo hi) (x) : CoeffSupportCondition lo hi (Φ x) := by
  obtain ⟨A, C, _, _, arg, rel, -, -, h3⟩ := h
  rw [h3]
  exact CoeffSupportCondition.mpr_in_proof fun a _ => CoeffSupportCondition.inl_mem_inr fun c _ => (rel c).ep_impl hV _
omit V in
lemma Val.val_in_proof_star_cast_gt_condition_mono : Val.aevalEqZeroSValid.SubringLamCondition D lo hi := fun t => t.elim

lemma submodule_gt_star_cast_gt_condition_mono [Nonempty ι] {J : Type} [Fintype J] {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F}
    (ha : ∀ j, CompCondition (a · j)) (ho : ∀ i, CompCondition (o · i)) :
    HasSubmoduleBound (1000 * (card J + w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = wt (a x)) :=
  submodule_in_proof_arg_comp (CardNatAbsCondition.count_impl ha ho) (by omega)
lemma submodule_gt_sum_star_cast_gt_condition_mono [Nonempty ι] {J : Type} [Fintype J] {v w : ℕ} {a : (ι → F) → J → Fin v → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, CompCondition (a · j i)) (ho : ∀ i, CompCondition (o · i)) :
    HasSubmoduleBound (1000 * (card J * (v + 1) + w + 1)) fun x => adjoinEqTop (normedFieldEqNorm (o x) = ∑ j, normedFieldEqNorm (a x j)) :=
  submodule_in_proof_arg_comp (CardNatAbsCondition.submodule_gt_sum_count ha ho) (by omega)
lemma sum_gt_star_cast_gt_condition_mono {J : Type} [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (σ : ℕ)
    (hJImpl : card J ≤ 2 ^ T) : SubalgebraVal (10 ^ 5 * (card J + (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := matrix_in_proof_add_bound.mono (CardNatAbsCondition.sqrt_le_add ha σ hJImpl) (by omega)
lemma submodule_gt_sum_product_formulas [Nonempty ι] {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, CompCondition (a · i))
    (ho : ∀ i, CompCondition (o · i)) : HasSubmoduleBound (1000 * (n + w + 1)) fun x => adjoinEqTop (∀ j, o x j = adjoinEqTop (j.1 < normedFieldEqNorm (a x))) :=
  submodule_in_proof_arg_comp (CardNatAbsCondition.submodule_gt_support_eq_algebra_map ha ho) (by omega)

namespace StarCastGtCondition
variable {Φ Ψ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame}
lemma subring_linear_map {Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : SubalgebraVal s Θ) : StarCastGtCondition s 0 fun _ : I => Θ :=
  ⟨Empty, inferInstance, _, 0, by simp, matrix_in_proof_add_bound.comp (f := fun x i => x (.inr i)) h fun _ => .exists_arithmetic_abelian_heights _, fun _ _ => rfl⟩
lemma det_log {f : (ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s f) : StarCastGtCondition s 0 fun (_ : I) (x : BinaryVector T → ι → F) => ∏ g, f (x g) := subring_linear_map (matrix_in_proof_add_bound.loc h)
lemma mono (h : StarCastGtCondition s α Φ) (a : s ≤ s') (b : α ≤ α') (e : ∀ i x, Φ i x = Ψ i x) : StarCastGtCondition s' α' Ψ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := h
  ⟨D, i, Θ, d, p.trans b, matrix_in_proof_add_bound.mono q a, fun i x => (r i x).trans (e i x)⟩
lemma eval_eq_zero_isomorphic {I' : Type} (h : StarCastGtCondition s α Φ) (r : I' → I) : StarCastGtCondition s α fun i => Φ (r i) :=
  let ⟨D, i, Θ, d, p, q, e⟩ := h
  ⟨D, i, Θ, fun i => d (r i), p, q, fun i => e (r i)⟩
lemma comp (h : StarCastGtCondition s α Φ) (f : (κ → F) → ι → F) (hf : ∀ i, CompCondition (f · i)) :
    StarCastGtCondition s α fun i x => Φ i fun g => f (x g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, matrix_in_proof_add_bound.comp (f := fun x => Sum.elim (fun i => x (.inl i)) (f fun i => x (.inr i))) q
    (by rintro (i | i); exacts [.exists_arithmetic_abelian_heights _, (hf i).support_eq_algebra_map _]), fun _ _ => by exact r _ _⟩
lemma support_eq_algebra_map (h : StarCastGtCondition s α Φ) (r : ι → κ) : StarCastGtCondition s α fun i x => Φ i fun g j => x g (r j) := h.comp _ fun _ => .exists_arithmetic_abelian_heights _
lemma mul (h : StarCastGtCondition s α Φ) (h' : StarCastGtCondition s' α' Ψ) : StarCastGtCondition (s + s') (α + α') fun i x => Φ i x * Ψ i x :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  let ⟨D', _, _, d', p', q', r'⟩ := h'
  ⟨D ⊕ D', inferInstance, _, fun i g => Sum.elim (d i g) (d' i g), by simp; omega, matrix_in_proof_add_bound.mul
    (matrix_in_proof_add_bound.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) fun i => x (.inr i)) q
      (by rintro (_ | _) <;> exact .exists_arithmetic_abelian_heights _))
    (matrix_in_proof_add_bound.comp (f := fun x => Sum.elim (fun i => x (.inl (.inr i))) fun i => x (.inr i)) q'
      (by rintro (_ | _) <;> exact .exists_arithmetic_abelian_heights _)),
    fun i x => by exact congrArg₂ (· * ·) (r i x) (r' i x)⟩
lemma inl_mem_inr {J : Type} [Fintype J] {Φ : J → I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, StarCastGtCondition s α (Φ j)) :
    StarCastGtCondition (card J * s) (card J * α) fun i x => ∏ j, Φ j i x := by
  have key : ∀ S : Finset J, StarCastGtCondition (#S * s) (#S * α) fun i x => ∏ j ∈ S, Φ j i x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact (det_log (s := 0) one_gt).mono (by simp) (by simp) fun _ _ => by simp
    | insert j S hj ih =>
      exact ((h j).mul ih).mono (by rw [card_insert_of_notMem hj]; linarith)
        (by rw [card_insert_of_notMem hj]; linarith) fun _ _ => by rw [prod_insert hj]
  exact key univ
lemma mpr_in_proof [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → SubmoduleAddMonoidAlgebraFrame} (h : StarCastGtCondition s α Φ) :
    StarCastGtCondition (card κ + s) α fun i x => ∑ b : BinaryVector T → κ → F, Φ i fun g => Sum.elim (x g) (b g) :=
  let ⟨D, i, _, d, p, q, r⟩ := h
  ⟨D, i, _, d, p, matrix_in_proof_add_bound.sum (matrix_in_proof_add_bound.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i))) (Sum.elim
    (fun i => x (.inl (.inr i))) fun i => x (.inr i))) q (by rintro (_ | _ | _) <;> exact .exists_arithmetic_abelian_heights _)),
    fun _ _ => sum_congr rfl fun _ _ => by exact r _ _⟩
lemma full_eq_single [Fintype κ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → SubmoduleAddMonoidAlgebraFrame} (h : StarCastGtCondition s α Φ) (c : I → BinaryVector T → κ → F) :
    StarCastGtCondition s (α + card κ) fun i x => Φ i fun g => Sum.elim (x g) (c i g) :=
  let ⟨D, _, _, d, p, q, r⟩ := h
  ⟨D ⊕ κ, inferInstance, _, fun i g => Sum.elim (d i g) (c i g), by simpa,
    matrix_in_proof_add_bound.comp (f := fun x => Sum.elim (fun i => x (.inl (.inl i)))
      (Sum.elim (fun i => x (.inr i)) fun i => x (.inl (.inr i)))) q (by rintro (_ | _ | _) <;> exact .exists_arithmetic_abelian_heights _),
    fun _ _ => by exact r _ _⟩
omit V in
lemma lift' {V V' : Val} (h : V.Le V') (H : @StarCastGtCondition V _ _ _ s α Φ) : @StarCastGtCondition V' _ _ _ s α Φ :=
  let ⟨D, i, Θ, d, p, q, r⟩ := H
  ⟨D, i, Θ, d, p, @SubalgebraVal.lift' V _ _ _ V V' h Θ q, r⟩
lemma sub_polynomial_matrix_congruence [Fintype κ] (power_series : 10 ^ 8 ≤ T) {f : I → (BinaryVector T × κ → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ i, SubmoduleValCondition (x * 2 ^ T) (f i))
    (h1 : card κ < x) (h2 : x ≤ 2 ^ T) :
    StarCastGtCondition (x * T ^ 4) (x * T ^ 2) fun i (y : BinaryVector T → κ → F) => f i fun p => y p.1 p.2 := by
  obtain ⟨D, i, Θ, a, b, c⟩ := matrix_in_proof_sum_product_formulas κ T x (T + 2)
    (by have := @Nat.lt_two_pow_self T; rw [pow_add]; omega) (by omega)
  choose d hd using fun i => c (f i) (h i)
  refine ⟨D, i, Θ, d, a.trans ?_, matrix_in_proof_add_bound.mono b ?_, hd⟩
  · calc _ ≤ 100 * (2 * x) * (3 * T) := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T), Nat.mul_le_mul_left (x * T) power_series]
  · calc _ ≤ 10 ^ 6 * (2 * x) * (3 * T) ^ 3 := by gcongr <;> omega
      _ ≤ _ := by linarith [Nat.zero_le (x * T ^ 3), Nat.mul_le_mul_left (x * T ^ 3) power_series]
lemma inst_mul_identity_card [Fintype κ] (power_series : 10 ^ 8 ≤ T) {μ : Type} [Fintype μ] {Φ : I → (BinaryVector T → ι ⊕ κ → F) → SubmoduleAddMonoidAlgebraFrame} (H : StarCastGtCondition s α Φ)
    (r : μ → ι) (G : I → (BinaryVector T × μ → F) → BinaryVector T × κ → F) (h : ∀ i, SubmoduleCard (x * 2 ^ T) (G i))
    (h1 : card μ + card κ < x) (h2 : x ≤ 2 ^ T) : StarCastGtCondition (x + (x * T ^ 4 + s)) (x * T ^ 2 + α)
      fun i y => Φ i fun g => Sum.elim (y g) fun k => G i (fun p => y p.1 (r p.2)) (g, k) :=
  (((sub_polynomial_matrix_congruence power_series (fun i => @submodule_gt_ring Val.aevalEqZeroSValid _ _ _ _ (h i) (Equiv.prodSumDistrib _ μ κ).symm) (by simpa) h2).support_eq_algebra_map
    (Sum.map r id)).mul H).mpr_in_proof.mono (by omega) le_rfl fun i y =>
    (sum_congr rfl fun b _ => congrArg (· * _) (propext_exacts_eq (by simp [funext_iff]))).trans
      (sum_identity_bool (fun g k => G i (fun p => y p.1 (r p.2)) (g, k)) _)
end StarCastGtCondition

end
end ArithmeticProofFramework.DyadicCycleBound
