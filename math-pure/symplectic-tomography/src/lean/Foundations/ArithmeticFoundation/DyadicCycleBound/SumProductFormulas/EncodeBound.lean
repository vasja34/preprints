-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.InlGt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

namespace CompUnusedVariablesTheorySubmoduleMembership
open LevelReduction
variable [Val] {ι J J' R submoduleSubmonoidEnd P W₀ : Type} [Fintype J] [Fintype J'] [Fintype R] {T s w k i₀ σ : ℕ}

lemma submodule_gt_encode_bound_sum_product_formulas {s : J → ℕ} {p : J → (ι → F) → Prop} (h : ∀ j, HasSubmoduleBound (s j) fun x => adjoinEqTop (p j x)) :
    HasSubmoduleBound (∑ j, s j) fun x => adjoinEqTop (∀ j, p j x) := submodule_in_proof_const (HasSubmoduleBound.prod_mem_card h) fun _ => (prod_identity _).symm

lemma sum_gt_prod_encode_bound {s : J → ℕ} {Θ : J → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (h : ∀ j, SubalgebraVal (s j) (Θ j)) :
    SubalgebraVal (∑ j, s j) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, SubalgebraVal (∑ j ∈ S, s j) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact submodule_arg (matrix_in_proof_add_bound.loc (one_gt (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih => exact submodule_arg (matrix_in_proof_add_bound.mul (h j) ih) (by simp [hj]) fun _ => prod_insert hj
  exact key univ

lemma submodule_gt_adjoin_eq_top [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, CompCondition (a · j)) (ho : CompCondition o) :
    HasSubmoduleBound (5 * card J + 1) fun x => adjoinEqTop (o x = 1 ↔ ∃ j, a x j = 1) := by
  let e := (Fintype.equivFin J).symm
  refine submodule_in_proof_const (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const (card J) (a := fun _ => 0) (fun _ => CompCondition.const _) (fun i => ha (e i)) (CompCondition.const 0) ho)
    fun x => propext_exacts_eq (iff_congr Iff.rfl ?_)
  have z : normedFieldEqNorm (0 : Fin (card J) → F) = 0 := by simp [sum_identity]
  simp only [zero_ne_one, and_false, or_false, z, pos_iff_ne_zero]
  rw [← z, injective_in_proof.ne_iff, Function.ne_iff, e.surjective.exists]
  exact exists_congr fun i => by rcases a_identity_sparse_compaction (a x (e i)) with h | h <;> simp [h]

lemma submodule_gt_encode_bound_nonempty [Nonempty ι] {a : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ j, CompCondition (a · j)) (ho : CompCondition o)
    (hJImpl : card J < 2 ^ w) : HasSubmoduleBound (1006 * (card J + w + 1)) fun x => adjoinEqTop (o x = 1 ↔ σ < wt (a x)) := by
  have le : ∀ x, wt (a x) ≤ card J := fun x => card_le_univ _
  refine submodule_in_proof_arg_comp (submodule_gt_start (B := Fin w) (submodule_gt_host (submodule_gt_star_cast_gt_condition_mono (fun j => (ha j).support_eq_algebra_map Sum.inl) fun i => CompCondition.exists_arithmetic_abelian_heights (.inr i))
    (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (fun i => CompCondition.const (valuationLeOne w (min σ (card J)) i)) (fun i => CompCondition.exists_arithmetic_abelian_heights (.inr i)) (CompCondition.const 0)
      (ho.support_eq_algebra_map Sum.inl))) (fun x => valuationLeOne w (wt (a x))) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false,
    k_identity ((min_le_right σ _).trans_lt hJImpl)]
  have e : normedFieldEqNorm u = wt (a x) ↔ u = valuationLeOne w (wt (a x)) := ⟨a_identity_sum_fin_eq_sum_range_extend_injective, fun h => h ▸ k_identity ((le x).trans_lt hJImpl)⟩
  rw [← e]
  refine and_congr_right fun h => iff_congr Iff.rfl ?_
  have h' : normedFieldEqNorm u = wt (a x) := h
  have := le x
  change min σ (card J) < normedFieldEqNorm u ↔ σ < wt (a x)
  omega

def toLinearMapToAddMonoidHom (i₀ : ℕ) (j : Fin k × Bool) : ℕ × Bool := (i₀ + j.1, j.2)
abbrev ZModTailDistSigData (lab : R → Option (ℕ × Bool)) (j : ℕ × Bool) := {r // lab r = some j}

variable {lab : R → Option (ℕ × Bool)}
lemma card_identity_encode_bound (κ : R → F) (j) : logLeFinrank lab κ j = wt fun r : ZModTailDistSigData lab j => κ r := by
  rw [logLeFinrank, wt]
  exact (card_bij (fun r _ => r.1) (fun r h => by simpa [r.2] using h) (fun _ _ _ _ => Subtype.ext)
    fun r h => by simpa [and_comm] using h).symm
lemma card_bound_encode_bound : ∑ j : Fin k × Bool, card (ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ j)) ≤ card R := by
  rw [← Fintype.card_sigma]
  refine Fintype.card_le_of_injective (fun p => p.2.1) ?_
  rintro ⟨j, r, h⟩ ⟨j', r', h'⟩ (rfl : r = r')
  have e := Option.some.inj (h.symm.trans h')
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : j = j' := Prod.ext (Fin.ext (Nat.add_left_cancel e1)) e2
  rfl
lemma lab_eq_j (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (j : ℕ × Bool) :
    (∀ κ, logLeFinrank lab κ j = 0) ∨ ∃ i : Fin k × Bool, toLinearMapToAddMonoidHom i₀ i = j := by
  by_cases h : ∃ r, lab r = some j
  · obtain ⟨r, h⟩ := h
    have := hl r j h
    exact .inr ⟨(⟨j.1 - i₀, by omega⟩, j.2), Prod.ext (by simp only [toLinearMapToAddMonoidHom]; omega) rfl⟩
  · exact .inl fun κ => card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ q => h ⟨r, q.1⟩)
lemma valuation_condition_iff_lab (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : R → F) :
    ¬ ValuationCondition σ lab κ ↔ ∃ i : Fin k × Bool, σ < logLeFinrank lab κ (toLinearMapToAddMonoidHom i₀ i) := by
  simp only [ValuationCondition, not_forall, not_le]
  refine ⟨fun ⟨j, h⟩ => ?_, fun ⟨i, h⟩ => ⟨_, h⟩⟩
  obtain e | ⟨i, rfl⟩ := lab_eq_j hl j
  exacts [absurd h (by simp [e]), ⟨i, h⟩]
lemma lab_iff_encode_bound (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (κ : J → R → F) :
    (∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) ↔ ∀ i : Fin k × Bool, ∑ q, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) ≤ σ := by
  refine ⟨fun h i => h _, fun h j => ?_⟩
  obtain e | ⟨i, rfl⟩ := lab_eq_j hl j
  exacts [by simp [e], h i]

lemma dist_bound_le_n {σ₁ N : ℕ} (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (h : 2 * k * σ ≤ σ₁ * N)
    {κ : J → R → F} (hκ : ∀ j, ∑ q, logLeFinrank lab (κ q) j ≤ σ) : dist_bound_power_estimates (fun q => ¬ ValuationCondition σ₁ lab (κ q)) ≤ N := by
  refine Nat.le_of_mul_le_mul_left (c := σ₁ + 1) ?_ σ₁.succ_pos
  calc (σ₁ + 1) * dist_bound_power_estimates (fun q => ¬ ValuationCondition σ₁ lab (κ q))
      ≤ ∑ q, ∑ i : Fin k × Bool, logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i) := by
        rw [dist_bound_power_estimates, card_filter, mul_sum]
        refine sum_le_sum fun q _ => ?_
        split_ifs with a
        · simp
        · obtain ⟨i, hi⟩ := (valuation_condition_iff_lab hl _).1 a
          exact (mul_one _).le.trans (hi.succ_le.trans
            (single_le_sum (f := fun i => logLeFinrank lab (κ q) (toLinearMapToAddMonoidHom i₀ i)) (fun _ _ => zero_le) (mem_univ i)))
    _ ≤ ∑ i : Fin k × Bool, σ := by rw [sum_comm]; exact sum_le_sum fun i _ => hκ _
    _ ≤ (σ₁ + 1) * N := by simp; nlinarith

lemma submodule_gt_valuation_condition [Nonempty ι] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k) (hR : card R < 2 ^ w)
    {κ : (ι → F) → R → F} {o : (ι → F) → F} (hκ : ∀ r, CompCondition (κ · r)) (ho : CompCondition o) :
    HasSubmoduleBound (3000 * (card R + (k + 1) * (w + 1))) fun x => adjoinEqTop (o x = 1 ↔ ¬ ValuationCondition σ lab (κ x)) := by
  refine submodule_in_proof_arg_comp (submodule_gt_start (B := Fin k × Bool) (submodule_gt_host (submodule_gt_encode_bound_sum_product_formulas fun i => submodule_gt_encode_bound_nonempty (σ := σ)
    (fun r : ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i) => (hκ r).support_eq_algebra_map Sum.inl) (CompCondition.exists_arithmetic_abelian_heights (.inr i)) ((Fintype.card_subtype_le _).trans_lt hR))
    (submodule_gt_adjoin_eq_top (fun i => CompCondition.exists_arithmetic_abelian_heights (.inr i)) (ho.support_eq_algebra_map Sum.inl))) (fun x i => adjoinEqTop (σ < logLeFinrank lab (κ x) (toLinearMapToAddMonoidHom i₀ i)))
    fun x u => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← card_identity_encode_bound, funext_iff, iff_a_identity, valuation_condition_iff_lab hl]
    exact and_congr_right fun h => by simp only [h]
  · have := card_bound_encode_bound (lab := lab) (k := k) (i₀ := i₀)
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith [Nat.zero_le (k * w)]

lemma lab_gt_encode_bound {Q : Type} [Fintype Q] (hl : ∀ r j, lab r = some j → i₀ ≤ j.1 ∧ j.1 < i₀ + k)
    (hQ : card Q * card R ≤ 2 ^ T) {κ : (ι → F) → Q → R → F} (hκ : ∀ q r, CompCondition (κ · q r)) :
    SubalgebraVal (10 ^ 5 * (card Q * card R + 2 * k * (T + 1) ^ 2)) fun x : BinaryVector T → ι → F =>
      adjoinEqTop (∀ j, ∑ q : BinaryVector T × Q, logLeFinrank lab (κ (x q.1) q.2) j ≤ σ) := by
  refine submodule_arg (sum_gt_prod_encode_bound fun i : Fin k × Bool => sum_gt_star_cast_gt_condition_mono (J := Q × ZModTailDistSigData lab (toLinearMapToAddMonoidHom i₀ i))
    (fun p => hκ p.1 p.2) σ ?_) ?_ fun x => ?_
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)).trans hQ
  · have := Nat.mul_le_mul_left (card Q) (card_bound_encode_bound (lab := lab) (k := k) (i₀ := i₀))
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    nlinarith
  · rw [prod_identity, lab_iff_encode_bound hl]
    simp only [card_identity_encode_bound, wt, card_filter, Fintype.sum_prod_type]

def encodeBoundMaskedFourVertexModel (e : submoduleSubmonoidEnd ≃ Fin w) (n : ℕ) (t : submoduleSubmonoidEnd) : F := valuationLeOne w n (e t)
lemma encode_bound_iff (e : submoduleSubmonoidEnd ≃ Fin w) {n : ℕ} (h : n < 2 ^ w) (t : submoduleSubmonoidEnd → F) :
    t = encodeBoundMaskedFourVertexModel e n ↔ normedFieldEqNorm (fun i => t (e.symm i)) = n := by
  refine ⟨fun q => by simpa [q, encodeBoundMaskedFourVertexModel] using k_identity h, fun q => funext fun i => ?_⟩
  simpa [encodeBoundMaskedFourVertexModel] using congrFun (a_identity_sum_fin_eq_sum_range_extend_injective q) (e i)
lemma injective_encode_bound (e : submoduleSubmonoidEnd ≃ Fin w) {N : ℕ} (h : N ≤ 2 ^ w) : ∀ a < N, ∀ b < N, encodeBoundMaskedFourVertexModel e a = encodeBoundMaskedFourVertexModel e b → a = b :=
  fun a ha b hb q => ((encode_bound_iff e (ha.trans_le h) _).1 rfl).symm.trans ((encode_bound_iff e (hb.trans_le h) _).1 q)

lemma elim_gt_setoid_membership [Nonempty ι] [Fintype submoduleSubmonoidEnd] (e : submoduleSubmonoidEnd ≃ Fin w) (hJImpl : card J < 2 ^ w) (hJ' : card J' ≤ 2 ^ w)
    {c : (ι → F) → J → Bool ⊕ submoduleSubmonoidEnd → F} {c' : (ι → F) → J' → Bool ⊕ submoduleSubmonoidEnd → F} (hc : ∀ j t, CompCondition (c · j t))
    (hc' : ∀ j t, CompCondition (c' · j t)) :
    HasSubmoduleBound (10 * (card J + card J' + 1) * (w + 1)) fun x => adjoinEqTop (ElimCondInlCondition (encodeBoundMaskedFourVertexModel e) (c x) (c' x)) := by
  have lt : ∀ (S : J → Prop) t, add_bound_sum_product_formulas S t < 2 ^ w := fun S t => (card_le_univ _).trans_lt hJImpl
  have v : ∀ t, CompCondition fun x : ι ⊕ Fin (card J + 1) × Fin w → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  refine (submodule_gt_sparse_compaction (G := Fin (card J + 1)) (v := fun x g => add_bound_sum_product_formulas (c x · (.inl true) = 1) g) (fun x g => lt _ _)
    (p := fun x n => (∀ j, c x j (.inl false) = 0 ∧
        normedFieldEqNorm (fun i => c x j (.inr (e.symm i))) = n (Fintype.equivFin J j).castSucc) ∧
      ∀ j, (c' x j (.inl false) = 1 ∧ (fun t => c' x j (.inr t)) = encodeBoundMaskedFourVertexModel e (equivFinInlGt j)) ∧
        (c' x j (.inl true) = 1 ↔ equivFinInlGt j < n (.last _)))
    (submodule_gt_add_bound (fun j => (hc j _).support_eq_algebra_map Sum.inl) fun t i => v (t, i))
    (submodule_in_proof_const (submodule_gt_host
      (submodule_gt fun j => submodule_gt_host (submodule_gt_arg_comp ((hc j (.inl false)).support_eq_algebra_map Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 0)
        (submodule_gt_lie_subalgebra_lie_span (fun i => (hc j (.inr (e.symm i))).support_eq_algebra_map Sum.inl) fun i => v ((Fintype.equivFin J j).castSucc, i)))
      (submodule_gt fun j => submodule_gt_host
        (submodule_gt_host (submodule_gt_arg_comp ((hc' j (.inl false)).support_eq_algebra_map Sum.inl) (.const 0) (.const 0) fun a _ _ => a = 1)
          (submodule_gt_lie_subalgebra_lie_span (fun t => (hc' j (.inr t)).support_eq_algebra_map Sum.inl) fun t => .const (encodeBoundMaskedFourVertexModel e (equivFinInlGt j) t)))
        (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (fun i => .const (valuationLeOne w (equivFinInlGt j) i)) (fun i => v (.last _, i)) (.const 0)
          ((hc' j (.inl true)).support_eq_algebra_map Sum.inl)))) fun x => ?_)).mono ?_ fun x => propext_exacts_eq ?_
  · simp only [injective_in_proof.eq_iff, zero_ne_one, and_false, or_false, k_identity ((equiv_fin_lt_card_inl_gt _).trans_le hJ')]
  · simp only [Fintype.card_fin, Fintype.card_congr e]
    nlinarith [Nat.zero_le (card J * w), Nat.zero_le (card J' * w)]
  · have e1 : ∀ (S : J → Prop) j, add_bound_sum_product_formulas S (Fintype.equivFin J j).castSucc = finrankLeMinpoly S j := fun _ _ => rfl
    have e2 : ∀ S : J → Prop, add_bound_sum_product_formulas S (Fin.last (card J)) = dist_bound_power_estimates S := add_bound_identity
    have nonnegativeLtOne : ∀ (S : J → Prop) j, finrankLeMinpoly S j < 2 ^ w := fun S j => lt S (Fintype.equivFin J j)
    simp only [e1, e2, ← fun S j => encode_bound_iff e (nonnegativeLtOne S j) fun t => c x j (.inr t)]
    simp only [ElimCondInlCondition, funext_iff, elimCondSumProductFormulas, elimCondInlGt, Sum.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, cond, a_identity_arg_comp,
      and_true, iff_a_identity]
    exact and_congr Iff.rfl (forall_congr' fun j => by tauto)

variable [Fintype P] [Fintype W₀] {recInl : (P ⊕ W₀ → F) → SubmoduleAddMonoidAlgebraFrame} {a : (ι → F) → F} {p : (ι → F) → P → F}
  {y : (ι → F) → W₀ → F}
lemma submodule_gt_encode_bound [Nonempty ι] (h : SubmoduleValCondition s recInl) (ha : CompCondition a) (hp : ∀ i, CompCondition (p · i)) (hy : ∀ i, CompCondition (y · i)) :
    HasSubmoduleBound (10 * card W₀ + 10 * s) fun x => submoduleRecInl recInl (a x) (p x) (y x) :=
  submodule_identity_sum_fin_eq_sum_range_extend_injective ha (submodule_gt_lie_subalgebra_lie_span hy fun _ => .const 0) ((HasSubmoduleBound.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
lemma submodule_gt_comp_condition [Nonempty ι] (h : SubmoduleValCondition s recInl) (ha : CompCondition a) (hp : ∀ i, CompCondition (p · i)) (hy : ∀ i, CompCondition (y · i)) :
    HasSubmoduleBound (10 * s + 10 * (card P + card W₀)) fun x => submoduleInlGt recInl (a x) (p x) (y x) :=
  submodule_identity_sum_fin_eq_sum_range_extend_injective ha ((HasSubmoduleBound.lift h).comp (g := fun x => Sum.elim (p x) (y x)) (Sum.rec hp hy))
    (submodule_gt_host (submodule_gt_lie_subalgebra_lie_span hp fun _ => .const 0) (submodule_gt_lie_subalgebra_lie_span hy fun _ => .const 0))

end CompUnusedVariablesTheorySubmoduleMembership
end
end ArithmeticProofFramework.DyadicCycleBound
