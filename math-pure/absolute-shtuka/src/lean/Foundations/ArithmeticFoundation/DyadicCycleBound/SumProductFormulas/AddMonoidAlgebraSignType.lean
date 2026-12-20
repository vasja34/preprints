-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.TacticSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : MatrixAddMonoidAlgebraFrame → Prop} {a b w : SubmoduleAddMonoidAlgebraFrame} {ι : Type}

private lemma add_identity_support_le_univ (e e' : MatrixAddMonoidAlgebraFrame) : supportLeUniv (e + e') = supportLeUniv e + supportLeUniv e' :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma finsupp_eq_k_add_monoid_algebra_sign_type (i : ℕ) (k : ℤ) : supportLeUniv (Finsupp.single i k) = k := Finsupp.sum_single_index rfl
private lemma value_eq_zero_add_monoid_algebra_sign_type : supportLeUniv 0 = 0 := rfl
private lemma range_identity_add_monoid_algebra_sign_type {e : MatrixAddMonoidAlgebraFrame} (h : ∀ j ∈ e.support, j < i) : supportLeUniv e = ∑ k ∈ range i, e k :=
  Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ fun _ _ => rfl
private lemma nat_abs_identity_add_monoid_algebra_sign_type {e : MatrixAddMonoidAlgebraFrame} {s : Finset ℕ} (h : e.support ⊆ s) : lengthInProof e = ∑ k ∈ s, (e k).natAbs :=
  Finsupp.sum_of_support_subset e h _ fun _ _ => rfl
private lemma add_bound_add_monoid_algebra_sign_type (e e' : MatrixAddMonoidAlgebraFrame) : lengthInProof (e + e') ≤ lengthInProof e + lengthInProof e' := by
  rw [nat_abs_identity_add_monoid_algebra_sign_type (Finsupp.support_add (g₁ := e) (g₂ := e')), nat_abs_identity_add_monoid_algebra_sign_type (e := e) subset_union_left,
    nat_abs_identity_add_monoid_algebra_sign_type (e := e') subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun k _ => Int.natAbs_add_le _ _
private lemma finsupp_eq_nat_abs (i : ℕ) (k : ℤ) : lengthInProof (Finsupp.single i k) = k.natAbs := Finsupp.sum_single_index rfl
private lemma nat_abs_bound_box (e : MatrixAddMonoidAlgebraFrame) (k : ℕ) : (e k).natAbs ≤ lengthInProof e := by
  rw [nat_abs_identity_add_monoid_algebra_sign_type (subset_insert k e.support)]
  exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)

private lemma submodule_eq_add_monoid_algebra (z : ℤ) : (z : SubmoduleAddMonoidAlgebraFrame) = AddMonoidAlgebra.single 0 z := by
  rw [AddMonoidAlgebra.intCast_def, Int.cast_id]
private lemma w_eq_coeff (w : SubmoduleAddMonoidAlgebraFrame) : w = ∑ e ∈ w.coeff.support, AddMonoidAlgebra.single e (w.coeff e) :=
  (AddMonoidAlgebra.sum_coeff_single w).symm

private def wt (D : ℕ) (e : MatrixAddMonoidAlgebraFrame) : ℝ := 2 ^ ((lengthInProof e : ℝ) / D)
private lemma one_bound_sum_product_formulas (D : ℕ) (e : MatrixAddMonoidAlgebraFrame) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma value_nonneg_add_monoid_algebra_sign_type (D : ℕ) (e : MatrixAddMonoidAlgebraFrame) : 0 ≤ wt D e := zero_le_one.trans (one_bound_sum_product_formulas D e)
private lemma with_top_le_add (D : ℕ) (e e' : MatrixAddMonoidAlgebraFrame) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D))
  exact_mod_cast add_bound_add_monoid_algebra_sign_type e e'
private lemma coeff_identity_add_monoid_algebra_sign_type {s : Finset MatrixAddMonoidAlgebraFrame} (h : w.coeff.support ⊆ s) :
    idealEqLog D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e :=
  Finsupp.sum_of_support_subset w.coeff h _ fun _ _ => by simp
private lemma add_monoid_algebra_eq_mul (e : MatrixAddMonoidAlgebraFrame) (z : ℤ) : idealEqLog D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  rw [idealEqLog, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), wt]
private lemma coeff_bound_sum_product_formulas (e : MatrixAddMonoidAlgebraFrame) : |(w.coeff e : ℝ)| * wt D e ≤ idealEqLog D w := by
  rw [coeff_identity_add_monoid_algebra_sign_type (subset_insert e w.coeff.support)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (value_nonneg_add_monoid_algebra_sign_type D e)) (mem_insert_self _ _)
private lemma coeff_bound_add_monoid_algebra_sign_type : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ idealEqLog D w := by
  rw [coeff_identity_add_monoid_algebra_sign_type Subset.rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (one_bound_sum_product_formulas D e)

lemma value_nonneg (D w) : 0 ≤ idealEqLog D w :=
  (mul_nonneg (abs_nonneg _) (value_nonneg_add_monoid_algebra_sign_type D 0)).trans (coeff_bound_sum_product_formulas (w := w) 0)
@[simp] lemma value_eq_zero_ideal_eq_log : idealEqLog D 0 = 0 := by simp [idealEqLog]
@[simp] lemma one_identity_add_monoid_algebra_sign_type : idealEqLog D 1 = 1 := by simp [AddMonoidAlgebra.one_def, add_monoid_algebra_eq_mul, wt, lengthInProof]
@[simp] lemma coeff_identity_coeff_eq : idealEqLog D (-w) = idealEqLog D w := by
  rw [coeff_identity_add_monoid_algebra_sign_type (w := -w) (s := w.coeff.support) (by simp), coeff_identity_add_monoid_algebra_sign_type (w := w) Subset.rfl]
  simp
lemma support_le_add_add_monoid_algebra_sign_type : idealEqLog D (a + b) ≤ idealEqLog D a + idealEqLog D b := by
  have h : (a + b).coeff.support ⊆ a.coeff.support ∪ b.coeff.support := by
    rw [AddMonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [coeff_identity_add_monoid_algebra_sign_type h, coeff_identity_add_monoid_algebra_sign_type (w := a) subset_union_left, coeff_identity_add_monoid_algebra_sign_type (w := b) subset_union_right,
    ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [← add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (value_nonneg_add_monoid_algebra_sign_type D e)
private lemma sum_bound_add_monoid_algebra_sign_type (s : Finset ι) (f : ι → SubmoduleAddMonoidAlgebraFrame) : idealEqLog D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, idealEqLog D (f i) :=
  Finset.le_sum_of_subadditive (idealEqLog D) value_eq_zero_ideal_eq_log.le (fun _ _ => support_le_add_add_monoid_algebra_sign_type) s f
lemma mul_le_card : idealEqLog D (a * b) ≤ idealEqLog D a * idealEqLog D b := by
  conv_lhs => rw [w_eq_coeff a, w_eq_coeff b, sum_mul_sum]
  rw [coeff_identity_add_monoid_algebra_sign_type (w := a) Subset.rfl, coeff_identity_add_monoid_algebra_sign_type (w := b) Subset.rfl, sum_mul_sum]
  refine (sum_bound_add_monoid_algebra_sign_type _ _).trans (sum_le_sum fun e _ => (sum_bound_add_monoid_algebra_sign_type _ _).trans (sum_le_sum fun e' _ => ?_))
  rw [AddMonoidAlgebra.single_mul_single, add_monoid_algebra_eq_mul, Int.cast_mul, abs_mul, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (with_top_le_add D e e') (by positivity)
lemma sum_bound_sum_product_formulas (s : Finset ι) (f : ι → SubmoduleAddMonoidAlgebraFrame) : idealEqLog D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, idealEqLog D (f i) := sum_bound_add_monoid_algebra_sign_type s f
lemma prod_bound (s : Finset ι) (f : ι → SubmoduleAddMonoidAlgebraFrame) : idealEqLog D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, idealEqLog D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact mul_le_card.trans (mul_le_mul_of_nonneg_left ih (value_nonneg _ _))
lemma SignTypeExactsCondition.filter_le_b (h : SignTypeExactsCondition w) : idealEqLog D w ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp
lemma one_bound_add_monoid_algebra_sign_type (p : Prop) : idealEqLog D (adjoinEqTop p) ≤ 1 := (SignTypeExactsCondition.adjoin_eq_top p).filter_le_b
lemma mono_bound {p : SignType × ℤ} (h : |p.2| ≤ D) : idealEqLog D (mono i p) ≤ 2 := by
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ ?_ (Nat.cast_nonneg D))).trans
      (Real.rpow_one 2).le
    rw [finsupp_eq_nat_abs, Nat.cast_le]
    exact Int.ofNat_le.1 ((Int.natCast_natAbs p.2).trans_le h)
  rw [mono, add_monoid_algebra_eq_mul]
  exact (mul_le_of_le_one_left (value_nonneg_add_monoid_algebra_sign_type _ _) h1).trans h2
lemma pow_identity_add_monoid_algebra_sign_type (e : MatrixAddMonoidAlgebraFrame) : idealEqLog D (normEqCastGt e) = 2 ^ ((lengthInProof e : ℝ) / D) := by simp [normEqCastGt, add_monoid_algebra_eq_mul, wt]
lemma aeval_identity_le_max {c : ℕ} (h : idealEqLog D w ≤ 2 ^ c) (e : MatrixAddMonoidAlgebraFrame) : |w.coeff e| ≤ 2 ^ c := by
  have := ((le_mul_of_one_le_right (abs_nonneg _) (one_bound_sum_product_formulas D e)).trans (coeff_bound_sum_product_formulas (w := w) e)).trans h
  exact_mod_cast this
lemma fin_bound {c : ℕ} (hD : 0 < D) (h : idealEqLog D w ≤ 2 ^ c) {e : MatrixAddMonoidAlgebraFrame} (he : e ∈ w.coeff.support) : lengthInProof e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ (c : ℝ) := by
    rw [Real.rpow_natCast]
    exact ((le_mul_of_one_le_left (value_nonneg_add_monoid_algebra_sign_type D e) h1).trans (coeff_bound_sum_product_formulas e)).trans h
  rw [wt, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀' (by exact_mod_cast hD)] at h2
  exact_mod_cast h2

private lemma add_monoid_algebra_single_add_monoid_algebra_sign_type {e : MatrixAddMonoidAlgebraFrame} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    CoeffSupportCondition lo hi (AddMonoidAlgebra.single e z) := fun e' heImpl => by
  rw [AddMonoidAlgebra.coeff_single] at heImpl
  rwa [mem_singleton.1 (Finsupp.support_single_subset heImpl)]
lemma CoeffSupportCondition.mono (h : CoeffSupportCondition lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : CoeffSupportCondition lo' hi' w :=
  fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma CoeffSupportCondition.aeval_iff : CoeffSupportCondition lo hi 0 := fun e he => by simp at he
lemma CoeffSupportCondition.nat_abs_mv_polynomial (z : ℤ) : CoeffSupportCondition lo hi (z : SubmoduleAddMonoidAlgebraFrame) := submodule_eq_add_monoid_algebra z ▸ add_monoid_algebra_single_add_monoid_algebra_sign_type z (by simp)
lemma SignTypeExactsCondition.ep_impl (h : SignTypeExactsCondition w) : CoeffSupportCondition lo hi w := by
  obtain ⟨s, rfl⟩ := h
  rw [← SignType.intCast_cast]
  exact CoeffSupportCondition.nat_abs_mv_polynomial _
lemma CoeffSupportCondition.add (h : CoeffSupportCondition lo hi a) (h' : CoeffSupportCondition lo hi b) : CoeffSupportCondition lo hi (a + b) := fun e he => by
  rw [AddMonoidAlgebra.coeff_add] at he
  exact (mem_union.1 (Finsupp.support_add he)).elim (h e) (h' e)
lemma CoeffSupportCondition.mul (h : CoeffSupportCondition lo hi a) (h' : CoeffSupportCondition lo hi b) : CoeffSupportCondition lo hi (a * b) := fun e he j hj => by
  obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  exact (mem_union.1 (Finsupp.support_add hj)).elim (h e₁ h₁ j) (h' e₂ h₂ j)
lemma CoeffSupportCondition.mpr_in_proof {s : Finset ι} {f : ι → SubmoduleAddMonoidAlgebraFrame} (h : ∀ i ∈ s, CoeffSupportCondition lo hi (f i)) : CoeffSupportCondition lo hi (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => CoeffSupportCondition.add) CoeffSupportCondition.aeval_iff h
lemma CoeffSupportCondition.inl_mem_inr {s : Finset ι} {f : ι → SubmoduleAddMonoidAlgebraFrame} (h : ∀ i ∈ s, CoeffSupportCondition lo hi (f i)) : CoeffSupportCondition lo hi (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => CoeffSupportCondition.mul) SignTypeExactsCondition.ack_membership.ep_impl h
lemma mono_in_proof_add_monoid_algebra_sign_type (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : CoeffSupportCondition lo hi (mono i p) :=
  add_monoid_algebra_single_add_monoid_algebra_sign_type _ fun j hj => by
    rw [mem_singleton.1 (Finsupp.support_single_subset hj)]
    exact ⟨h1, h2⟩
lemma add_monoid_algebra_add_monoid_algebra_sign_type {e : MatrixAddMonoidAlgebraFrame} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : CoeffSupportCondition lo hi (normEqCastGt e) := add_monoid_algebra_single_add_monoid_algebra_sign_type 1 h

private lemma coeff_sum_eq_zero : coeffSum P 0 = 0 := by simp [coeffSum]
private lemma coeff_sum_eq_coeff :
    coeffSum P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-supportLeUniv e) else 0 := rfl
lemma coeff_sum_identity_add_monoid_algebra_sign_type : coeffSum P (a + b) = coeffSum P a + coeffSum P b := by
  unfold coeffSum
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun e => by simp) fun e x y => ?_
  split_ifs <;> simp [add_mul]
lemma coeff_sum_identity (s : Finset ι) (f : ι → SubmoduleAddMonoidAlgebraFrame) : coeffSum P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffSum P (f i) :=
  map_sum (⟨⟨coeffSum P, coeff_sum_eq_zero⟩, fun _ _ => coeff_sum_identity_add_monoid_algebra_sign_type⟩ : SubmoduleAddMonoidAlgebraFrame →+ ℚ) f s
lemma coeff_sum_identity_coeff_sum (z : ℤ) : coeffSum P ((z : SubmoduleAddMonoidAlgebraFrame) * w) = z * coeffSum P w := by
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]
  exact map_zsmul (⟨⟨coeffSum P, coeff_sum_eq_zero⟩, fun _ _ => coeff_sum_identity_add_monoid_algebra_sign_type⟩ : SubmoduleAddMonoidAlgebraFrame →+ ℚ) z w
lemma coeff_sum_eq_pow (e : MatrixAddMonoidAlgebraFrame) (z : ℤ) :
    coeffSum P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-supportLeUniv e) else 0 := by
  rw [coeffSum, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma coeff_sum_identity_private (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    coeffSum P (a * b) = coeffSum P a * ev b := by
  conv_lhs => rw [w_eq_coeff a, w_eq_coeff b, sum_mul_sum]
  rw [coeff_sum_eq_coeff (w := a), ev, coeff_sum_eq_coeff (w := b), sum_mul_sum, coeff_sum_identity]
  refine sum_congr rfl fun e _ => ?_
  rw [coeff_sum_identity]
  refine sum_congr rfl fun e' heImpl => ?_
  rw [AddMonoidAlgebra.single_mul_single, coeff_sum_eq_pow, ite_eq_left trivial, if_congr (hP e e' heImpl) rfl rfl]
  split_ifs
  · rw [add_identity_support_le_univ, neg_add, zpow_add₀ two_ne_zero, Int.cast_mul, mul_mul_mul_comm]
  · rw [zero_mul]
lemma search_procedure_mv_polynomial : ev (a * b) = ev a * ev b := coeff_sum_identity_private fun _ _ _ => Iff.rfl
lemma dep_mem_finsupp_add_monoid_algebra_sign_type (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  rw [ev, mono, coeff_sum_eq_pow, ite_eq_left trivial, finsupp_eq_k_add_monoid_algebra_sign_type]
lemma submodule_eq_z_add_monoid_algebra_sign_type (z : ℤ) : ev (z : SubmoduleAddMonoidAlgebraFrame) = z := by
  simp [ev, submodule_eq_add_monoid_algebra, coeff_sum_eq_pow, value_eq_zero_add_monoid_algebra_sign_type]
lemma coeff_sum_identity_sum_product_formulas (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : CoeffSupportCondition i (i + 1) b) :
    coeffSum P (a * b) = coeffSum P a * ev b := by
  refine coeff_sum_identity_private fun e e' heImpl => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' heImpl j hj
    exact mem_singleton.2 (by omega)
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma finsupp_iff_add_monoid_algebra_sign_type (h : j ≤ i) (e : MatrixAddMonoidAlgebraFrame) (k : ℤ) : RangeSubmoduleCondition H j (e + Finsupp.single i k) ↔ RangeSubmoduleCondition H j e := by
  refine forall₂_congr fun l hl => ?_
  have : ∑ m ∈ range (l + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (l + 1), e m :=
    sum_congr rfl fun m hm => by
      have : m ≠ i := by have := mem_range.1 hm; omega
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne this, add_zero]
  rw [this]
private lemma add_iff_range {e : MatrixAddMonoidAlgebraFrame} :
    RangeSubmoduleCondition H (i + 1) e ↔ RangeSubmoduleCondition H i e ∧ 0 < ∑ k ∈ range (i + 1), e k ∧ ∑ k ∈ range (i + 1), e k ≤ H i := by
  simp only [RangeSubmoduleCondition, Nat.forall_lt_succ_right]
private lemma add_iff_add_monoid_algebra_sign_type (h : CoeffSupportCondition 0 (i + 1) w) {e : MatrixAddMonoidAlgebraFrame} (he : e ∈ w.coeff.support) :
    RangeSubmoduleCondition H (i + 1) e ↔ RangeSubmoduleCondition H i e ∧ 0 < supportLeUniv e ∧ supportLeUniv e ≤ H i := by
  rw [add_iff_range, range_identity_add_monoid_algebra_sign_type fun j hj => (h e he j hj).2]
private lemma sub_pos_add_monoid_algebra_sign_type (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) {e : MatrixAddMonoidAlgebraFrame} (he : e ∈ w.coeff.support)
    (hw : RangeSubmoduleCondition H i e) : 0 < supportLeUniv e ∧ supportLeUniv e ≤ H (i - 1) := by
  obtain ⟨i, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  exact ((add_iff_add_monoid_algebra_sign_type h he).1 hw).2

private lemma coeff_sum_identity_coeff {Q : MatrixAddMonoidAlgebraFrame → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : coeffSum P w = coeffSum Q w :=
  sum_congr rfl fun e he => if_congr (h e he) rfl rfl
private lemma coeff_sum_identity_hnext (Q : MatrixAddMonoidAlgebraFrame → Prop) :
    coeffSum P w = coeffSum (fun e => P e ∧ Q e) w + coeffSum (fun e => P e ∧ ¬ Q e) w := by
  simp only [coeff_sum_eq_coeff, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases P e <;> by_cases Q e <;> simp [*]
private lemma coeff_sum_add_monoid_algebra_sign_type {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → supportLeUniv e ≤ k) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-k) (coeffSum P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - supportLeUniv e).toNat else 0, ?_⟩
  rw [coeff_sum_eq_coeff, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (h e he hp)), mul_left_comm, ← zpow_add₀ two_ne_zero]
    congr 2
    ring
  · simp
private lemma coeff_sum_le_pow {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ supportLeUniv e) :
    (|coeffSum P w| : ℝ) ≤ idealEqLog D w / 2 ^ k := by
  refine le_trans ?_ (div_le_div_of_nonneg_right coeff_bound_add_monoid_algebra_sign_type (by positivity))
  rw [coeff_sum_eq_coeff, Rat.cast_sum, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  split_ifs with hp
  · push_cast
    rw [abs_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, abs_of_pos (zpow_pos (two_pos (α := ℝ)) _)]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two (neg_le_neg (h e he hp))) (abs_nonneg _)
  · rw [Rat.cast_zero, abs_zero]
    positivity

lemma sub_pos_coeff_sum_le (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) : (|comapBoundZeroLeOneLe H i w| : ℝ) ≤ idealEqLog D w := by
  simpa [comapBoundZeroLeOneLe] using coeff_sum_le_pow (D := D) (k := 0) fun e he hw => (sub_pos_add_monoid_algebra_sign_type (H := H) hi h he hw).1.le
lemma coeff_sum_sub_pos (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) : AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-(H (i - 1) : ℤ)) (comapBoundZeroLeOneLe H i w) :=
  coeff_sum_add_monoid_algebra_sign_type fun _ he hw => (sub_pos_add_monoid_algebra_sign_type hi h he hw).2
lemma add_identity_add_monoid_algebra_sign_type (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) (hH : H (i - 1) ≤ H i) : comapBoundZeroLeOneLe H (i + 1) w = comapBoundZeroLeOneLe H i w := by
  refine coeff_sum_identity_coeff fun e he => ?_
  rw [add_iff_add_monoid_algebra_sign_type (h.mono le_rfl (Nat.le_succ i)) he, and_iff_left_iff_imp]
  intro hw
  obtain ⟨h1, h2⟩ := sub_pos_add_monoid_algebra_sign_type hi h he hw
  exact ⟨h1, h2.trans (Int.ofNat_le.2 hH)⟩
lemma finsupp_eq_pow_add_monoid_algebra_sign_type (h : 0 < H 0) (z : ℤ) :
    comapBoundZeroLeOneLe H 1 (normEqCastGt (Finsupp.single 0 (H 0)) * (z : SubmoduleAddMonoidAlgebraFrame)) = z / 2 ^ H 0 := by
  have hw : RangeSubmoduleCondition H 1 (Finsupp.single 0 (H 0)) := by simpa [RangeSubmoduleCondition] using h
  rw [comapBoundZeroLeOneLe, mul_comm, coeff_sum_identity_coeff_sum, normEqCastGt, coeff_sum_eq_pow, ite_eq_left hw, finsupp_eq_k_add_monoid_algebra_sign_type]
  simp [div_eq_mul_inv]

lemma CoreCondition.refl_impl {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : CoreCondition ε a a := ⟨0, by simpa using h⟩
lemma CoreCondition.trans {ε ε' a b c : ℚ} (h : CoreCondition ε a b) (h' : CoreCondition ε' b c) : CoreCondition (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', le_trans ?_ ((abs_add_le _ _).trans (add_le_add hz hz'))⟩
  refine le_of_eq (congrArg _ ?_)
  push_cast
  ring
lemma CoreCondition.mono {ε ε' a b : ℚ} (h : CoreCondition ε a b) (h' : ε ≤ ε') : CoreCondition ε' a b := h.imp fun _ k => k.trans h'
lemma CoreCondition.elim_sum_sum_type {ε a b : ℚ} (h : CoreCondition ε a b) (c : ℚ) : CoreCondition ε (a + c) (b + c) := by
  simpa only [CoreCondition, add_sub_add_right_eq_sub] using h

theorem trunc {c s : ℕ} (h : CoeffSupportCondition 0 (i + 1) w) (hn : idealEqLog D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    CoreCondition (1 / 2 ^ s) (comapBoundZeroLeOneLe H i w) (comapBoundZeroLeOneLe H (i + 1) w) := by
  obtain ⟨z, hz⟩ : AddMonoidAlgebraConditionAddMonoidAlgebraFrame (-0) (coeffSum (fun e => RangeSubmoduleCondition H i e ∧ supportLeUniv e ≤ 0) w) := coeff_sum_add_monoid_algebra_sign_type fun _ _ h => h.2
  have finsuppSingleRestrict := coeff_sum_le_pow (D := D) (w := w) (k := c + s)
    (P := fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ ¬ supportLeUniv e ≤ H i) fun e _ h => by have := h.2; omega
  have hnext : comapBoundZeroLeOneLe H (i + 1) w = coeffSum (fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ supportLeUniv e ≤ H i) w :=
    coeff_sum_identity_coeff fun e he => by rw [add_iff_add_monoid_algebra_sign_type h he, not_le, and_assoc]
  refine ⟨z, ?_⟩
  rw [hnext, comapBoundZeroLeOneLe, coeff_sum_identity_hnext fun e => supportLeUniv e ≤ 0, hz,
    coeff_sum_identity_hnext (P := fun e => RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) fun e => supportLeUniv e ≤ H i]
  have hle : idealEqLog D w / 2 ^ (c + s) ≤ 1 / 2 ^ s := by
    rw [pow_add, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hn) (by positivity)
  have hq : |coeffSum (fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ ¬ supportLeUniv e ≤ H i) w| ≤ 1 / 2 ^ s := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact finsuppSingleRestrict.trans hle
  convert hq using 2
  rw [neg_zero, zpow_zero]
  ring

lemma MatrixFinsuppCondition.refl_impl (w : SubmoduleAddMonoidAlgebraFrame) : MatrixFinsuppCondition i w w := fun _ _ _ => rfl
lemma MatrixFinsuppCondition.mul {a' b' : SubmoduleAddMonoidAlgebraFrame} (h : MatrixFinsuppCondition i a' a) (h' : MatrixFinsuppCondition i b' b) : MatrixFinsuppCondition i (a' * b') (a * b) := fun P hP L => by
  rw [← mul_assoc, h' P hP, mul_right_comm, h P hP, mul_assoc, mul_comm b]
lemma MatrixFinsuppCondition.mpr_in_proof {s : Finset ι} {f f' : ι → SubmoduleAddMonoidAlgebraFrame} (h : ∀ k ∈ s, MatrixFinsuppCondition i (f' k) (f k)) :
    MatrixFinsuppCondition i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := fun P hP L => by
  rw [mul_sum, mul_sum, coeff_sum_identity, coeff_sum_identity]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma MatrixFinsuppCondition.inl_mem_inr {s : Finset ι} {f f' : ι → SubmoduleAddMonoidAlgebraFrame} (h : ∀ k ∈ s, MatrixFinsuppCondition i (f' k) (f k)) :
    MatrixFinsuppCondition i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => exact MatrixFinsuppCondition.refl_impl _
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self _ _)).mul (ih fun l hl => h l (mem_insert_of_mem hl))
lemma MatrixFinsuppCondition.comap_bound_zero_le_one_le {a' : SubmoduleAddMonoidAlgebraFrame} (h : MatrixFinsuppCondition i a' a) (L : SubmoduleAddMonoidAlgebraFrame) : comapBoundZeroLeOneLe H i (L * a') = comapBoundZeroLeOneLe H i (L * a) :=
  h _ (fun e k => finsupp_iff_add_monoid_algebra_sign_type le_rfl e k) L
private lemma sign_type_eq_sum : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1
  | 0, n, h => ⟨Fin.elim0, by simpa using h⟩
  | c + 1, n, h => by
    by_cases hn : n < 2 ^ c
    · obtain ⟨b, hb⟩ := sign_type_eq_sum hn
      exact ⟨Fin.snoc (α := fun _ => SignType) b 0, by simp [Fin.sum_univ_castSucc, hb]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hn)
      obtain ⟨b, hb⟩ := sign_type_eq_sum (c := c) (n := m) (by rw [pow_succ] at h; omega)
      exact ⟨Fin.snoc (α := fun _ => SignType) b 1, by simp [Fin.sum_univ_castSucc, hb]⟩
lemma exp_bound_labelled_tensors {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  have hlt : z.natAbs < 2 ^ (c + 1) := by
    have : z.natAbs ≤ 2 ^ c := by exact_mod_cast (Int.natCast_natAbs z).trans_le h
    exact this.trans_lt (Nat.pow_lt_pow_succ one_lt_two)
  obtain ⟨b, hb⟩ := sign_type_eq_sum hlt
  rcases Int.natAbs_eq z with e | e
  · exact ⟨b, e.trans hb⟩
  · exact ⟨fun k => -b k, by rw [e, hb]; simp⟩
def matrixAddMonoidAlgebraSignType {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : MatrixAddMonoidAlgebraFrame := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section matrixAddMonoidAlgebraSignType
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma matrix_eq_sub_add_monoid_algebra_sign_type (hvImpl : v.Injective) (n : R → ℕ) (r : R) : matrixAddMonoidAlgebraSignType v d n (v r) = (n r : ℤ) - d := by
  rw [matrixAddMonoidAlgebraSignType, Finsupp.finsetSum_apply, Fintype.sum_eq_single r fun r' hr => Finsupp.single_eq_of_ne (hvImpl.ne hr).symm,
    Finsupp.single_eq_same]
private lemma matrix_eq_zero_add_monoid_algebra_sign_type (n : R → ℕ) (hj : j ∉ Set.range v) : matrixAddMonoidAlgebraSignType v d n j = 0 := by
  rw [matrixAddMonoidAlgebraSignType, Finsupp.finsetSum_apply]
  exact sum_eq_zero fun r _ => Finsupp.single_eq_of_ne fun e => hj ⟨r, e.symm⟩
private lemma matrix_gt_add_monoid_algebra_sign_type (hvImpl : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => matrixAddMonoidAlgebraSignType v d fun r => n r := fun n n' h => by
  ext r
  have := congrArg (fun e : MatrixAddMonoidAlgebraFrame => e (v r)) h
  simp only [matrix_eq_sub_add_monoid_algebra_sign_type hvImpl] at this
  omega
private lemma matrix_eq_e (hvImpl : v.Injective) {e : MatrixAddMonoidAlgebraFrame} (hl : lengthInProof e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (matrixAddMonoidAlgebraSignType v d fun r => n r) = e := by
  have hb : ∀ r, (e (v r)).natAbs ≤ d := fun r => (nat_abs_bound_box e _).trans hl
  refine ⟨fun r => ⟨(e (v r) + d).toNat, by have := hb r; omega⟩, Finsupp.ext fun j => ?_⟩
  by_cases hj : j ∈ Set.range v
  · obtain ⟨r, rfl⟩ := hj
    have := hb r
    simp only [matrix_eq_sub_add_monoid_algebra_sign_type hvImpl]
    omega
  · rw [matrix_eq_zero_add_monoid_algebra_sign_type _ hj, Finsupp.notMem_support_iff.1 (mt (he j) hj)]
end matrixAddMonoidAlgebraSignType

private lemma mono_submodule (s : SignType) (k : ℕ) : MatrixFinsuppCondition i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : SubmoduleAddMonoidAlgebraFrame) :=
  fun P hP L => by
    rw [coeff_sum_identity_sum_product_formulas hP (mono_in_proof_add_monoid_algebra_sign_type _ le_rfl (Nat.lt_succ_self i)), dep_mem_finsupp_add_monoid_algebra_sign_type, mul_comm L, coeff_sum_identity_coeff_sum, mul_comm]
    simp

theorem indicator_identity_add_monoid_algebra_sign_type {R : Type} [Fintype R] {v : R → ℕ} (hvImpl : v.Injective) {c : ℕ} (hD : 0 < D) (h : idealEqLog D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      MatrixFinsuppCondition i (∑ n, ∑ k, normEqCastGt (matrixAddMonoidAlgebraSignType v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  set ex : (R → Fin (2 * (D * c) + 1)) → MatrixAddMonoidAlgebraFrame := fun n => matrixAddMonoidAlgebraSignType v (D * c) fun r => n r with hex
  choose b hb using fun n => exp_bound_labelled_tensors (aeval_identity_le_max h (ex n))
  refine ⟨b, ?_⟩
  have hsupp : w.coeff.support ⊆ univ.image ex := fun e he => by
    obtain ⟨n, hn⟩ := matrix_eq_e hvImpl (fin_bound hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have hsum : ∑ n, ∑ k, normEqCastGt (ex n) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : SubmoduleAddMonoidAlgebraFrame) = w := by
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single w,
      Finsupp.sum_of_support_subset _ hsupp _ fun _ _ => AddMonoidAlgebra.single_zero _,
      sum_image (matrix_gt_add_monoid_algebra_sign_type hvImpl).injOn]
    refine sum_congr rfl fun n _ => ?_
    rw [← mul_sum, ← Int.cast_sum, ← hb n, submodule_eq_add_monoid_algebra, normEqCastGt, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  rw [← hsum]
  exact MatrixFinsuppCondition.mpr_in_proof fun n _ => MatrixFinsuppCondition.mpr_in_proof fun k _ => (MatrixFinsuppCondition.refl_impl _).mul (mono_submodule _ _)

end
end ArithmeticProofFramework.DyadicCycleBound
