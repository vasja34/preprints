-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)


noncomputable section

namespace LatticeIndexCardCarrierCoordinate
variable {D X Λ C submoduleSlotsIdle W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option submoduleSlotsIdle)) (op : X → C → (Λ → W) → SubmoduleAddMonoidAlgebraFrame)

def equivPermSomeCardFilterValLt (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma equiv_perm_eq_o (k : D) (b : Bool) (o : X) : equivPermSomeCardFilterValLt π k b (valuation_lt_one_gaussian_real_dist_condition_mono π k b o) = o := by cases b <;> simp [equivPermSomeCardFilterValLt, valuation_lt_one_gaussian_real_dist_condition_mono]
lemma equiv_perm_eq_v (k : D) (b : Bool) (v : X) : valuation_lt_one_gaussian_real_dist_condition_mono π k b (equivPermSomeCardFilterValLt π k b v) = v := by cases b <;> simp [equivPermSomeCardFilterValLt, valuation_lt_one_gaussian_real_dist_condition_mono]

def submoduleEqualityGadgets (submoduleSlotsIdle : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (submoduleSlotsIdle ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, equivPermSomeCardFilterValLt π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def submoduleElim (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → SubmoduleAddMonoidAlgebraFrame :=
  if i.2.2 < t then fun w => adjoinEqTop (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def submoduleSomeCardFilterValLt (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (submoduleSlotsIdle ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => submoduleEqualityGadgets π submoduleSlotsIdle v i (m i.1 (equivPermSomeCardFilterValLt π i.1 i.2.1 v))
def submoduleAdjoinEqTop (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → SubmoduleAddMonoidAlgebraFrame :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => submoduleElim cl W i (m i.1 (equivPermSomeCardFilterValLt π i.1 i.2.1 v))

lemma inr_iff_grind_role (v i) (t : D × X × Fin z) (b : Bool) : submoduleSomeCardFilterValLt π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (valuation_lt_one_gaussian_real_dist_condition_mono π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [submoduleSomeCardFilterValLt, submoduleEqualityGadgets, equiv_perm_eq_o, h]⟩
  rcases i with i | i
  · simp [submoduleSomeCardFilterValLt] at h
  · simp only [submoduleSomeCardFilterValLt, submoduleEqualityGadgets, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [equiv_perm_eq_v]⟩

lemma submodule_iff_some_card_filter_val_lt (t : D × X × Fin z) :
    (∀ b v i, submoduleSomeCardFilterValLt π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((inr_iff_grind_role ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((inr_iff_grind_role ..).1 e).1⟩

lemma submodule_ne_inr (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), submoduleSomeCardFilterValLt π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, submoduleSomeCardFilterValLt π m st v i ≠ some (some (.inr (t, b))) := by
  rw [submodule_iff_some_card_filter_val_lt]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (inr_iff_grind_role ..).2 ⟨h, rfl⟩, fun p hp => ((inr_iff_grind_role ..).1 hp).2⟩

lemma submodule_eq_inl {o : submoduleSlotsIdle} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), submoduleSomeCardFilterValLt π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [submoduleSomeCardFilterValLt] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [submoduleSomeCardFilterValLt] using hq)
    rfl
  · simp [submoduleSomeCardFilterValLt, submoduleEqualityGadgets] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma equiv_perm_le_sum : ∑ v, subgroupEquivEval (fun i : D × Bool × Fin z => i.2.2 < m i.1 (equivPermSomeCardFilterValLt π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [sum_identity_relative_inequality_at]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (equivPermSomeCardFilterValLt π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [dep_identity_cond_nonempty_of_card_le, Fin.card_filter_val_lt]; exact min_le_right ..

lemma finsupp_le_card : subgroupEquivEval (fun p : X × _ => submoduleSomeCardFilterValLt (z := z) π m st p.1 p.2 ≠ none) +
    subgroupEquivEval (fun p : X × _ => submoduleAdjoinEqTop π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (subgroupEquivEval (st v · ≠ none) + subgroupEquivEval (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := equiv_perm_le_sum (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (subgroupEquivEval (st v · ≠ none) + subgroupEquivEval (op v · ≠ 1)))).trans (by omega))
  simp only [sum_identity_relative_inequality_at (α := X), inl_identity_relative_inequality_at, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (cand_le (by simp [submoduleSomeCardFilterValLt]))
    (cand_le fun j => mt fun e => ?_)) (add_le_add (cand_le (by simp [submoduleSomeCardFilterValLt, submoduleEqualityGadgets])) (cand_le fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [submoduleAdjoinEqTop, Sum.elim_inl, e]
  rfl

lemma submodule_gt_some_card_filter_val_lt : subgroupEquivEval (fun p : X × _ => ∃ t, submoduleSomeCardFilterValLt (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (equiv_perm_le_sum (z := z) π m)
  simp only [sum_identity_relative_inequality_at (α := X), inl_identity_relative_inequality_at]
  exact sum_le_sum fun v _ => (add_le_add ((cand_le (by simp [submoduleSomeCardFilterValLt])).trans_eq value_eq_zero_cond_nonempty_of_card_le) le_rfl).trans
    ((zero_add _).trans_le (cand_le (by simp +contextual [submoduleSomeCardFilterValLt, submoduleEqualityGadgets])))

variable [Fintype W] [Zero W]
lemma iterated_preimage (x : submoduleSlotsIdle → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleSomeCardFilterValLt π m st v i) (w i)) * ∏ c, submoduleAdjoinEqTop π cl m op v c w =
      ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (w i)) * (∏ c, op v c w) *
        adjoinEqTop (∀ k b (j : Fin z), j < m k (equivPermSomeCardFilterValLt π k b v) → w (cl k b j) = y (k, equivPermSomeCardFilterValLt π k b v, j)) := by
  have e1 : ∀ s w, IsSaturatedImpl (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ IsSaturatedImpl x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, IsSaturatedImpl (Sum.elim x fun t : _ × Bool => y t.1) (submoduleEqualityGadgets π submoduleSlotsIdle v i t) w ↔
      w = if i.2.2 < t then y (i.1, equivPermSomeCardFilterValLt π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold submoduleEqualityGadgets
    split_ifs <;> rfl
  rw [inl_eq_sum]
  refine sum_congr rfl fun w _ => ?_
  have e3Impl : ∀ (g : D × Bool × Fin z → W) (f : _ → SubmoduleAddMonoidAlgebraFrame), ∑ u : _ → W, adjoinEqTop (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_identity_bool]
  simp only [Sum.forall, submoduleSomeCardFilterValLt, submoduleAdjoinEqTop, Sum.elim_inl, Sum.elim_inr, e1, e2, ← mul_identity_tactic_sign_type, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, e3Impl]
  refine congrArg _ (congrArg _ ?_)
  rw [propext_exacts_eq (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (equivPermSomeCardFilterValLt π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, equivPermSomeCardFilterValLt π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_identity]
  refine prod_congr rfl fun i _ => ?_
  unfold submoduleElim
  split_ifs with e <;> simp [e]

lemma equiv_perm_submodule (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (adjoinEqTop ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (equivPermSomeCardFilterValLt π k b v) → a v (cl k b j) = y (k, equivPermSomeCardFilterValLt π k b v, j)) : SubmoduleAddMonoidAlgebraFrame) =
      adjoinEqTop (∀ k o (j : Fin z), j < m k o → a (valuation_lt_one_gaussian_real_dist_condition_mono π k false o) (cl k false j) = a (valuation_lt_one_gaussian_real_dist_condition_mono π k true o) (cl k true j)) := by
  refine sum_identity_unit (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (valuation_lt_one_gaussian_real_dist_condition_mono π k b o) k b j (by rwa [equiv_perm_eq_o])
    rw [k, k, equiv_perm_eq_o, equiv_perm_eq_o]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [equiv_perm_eq_v] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma value_impl (x : submoduleSlotsIdle → W) :
    ∑ a : X → Λ → W, (∏ v, adjoinEqTop (∀ i, IsSaturatedImpl x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      adjoinEqTop (∀ k o (j : Fin z), j < m k o → a (valuation_lt_one_gaussian_real_dist_condition_mono π k false o) (cl k false j) = a (valuation_lt_one_gaussian_real_dist_condition_mono π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, adjoinEqTop (∀ t, (∀ b v i, submoduleSomeCardFilterValLt π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl (Sum.elim x fun t => y t.1) (submoduleSomeCardFilterValLt π m st v i) (w i)) *
        ∏ c, submoduleAdjoinEqTop π cl m op v c w := by
  simp only [iterated_preimage, submodule_iff_some_card_filter_val_lt, ← sum_identity_cond_false, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← equiv_perm_submodule, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => adjoinEqTop _), prod_identity, mul_left_comm, mul_identity_tactic_sign_type]

end LatticeIndexCardCarrierCoordinate

lemma sum_le_b_some_card_filter_val_lt {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have k1Impl : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at k1Impl
  exact_mod_cast k1Impl

lemma IdealMvPowerSeries.pow_le_pow_iff_right_one_lt_two {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : IdealMvPowerSeries m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    DecCardCondition e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @submodule_in_proof_arg_comp Val.aevalEqZeroSValid _ _ _ _ c h2⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
