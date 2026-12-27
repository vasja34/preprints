-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.Deduction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {ι κ J submoduleSubmonoidEnd Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] {s s' : ℕ}
def mvPolynomialPolynomialSubmodule (u f : F) : SubmoduleAddMonoidAlgebraFrame := if u = 1 then adjoinEqTop (f = 1) else if f = 1 then -1 else 1
lemma add_eq_zero_submodule {α : Type} {P : α → Prop} {f : α → α} {W : α → SubmoduleAddMonoidAlgebraFrame} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * adjoinEqTop (P a) + W (f a) * adjoinEqTop (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma valuation_strict_bound_submodule {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → SubmoduleAddMonoidAlgebraFrame} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * adjoinEqTop (p b) = adjoinEqTop q := by
  simp only [h, ← mul_identity_tactic_sign_type, mul_left_comm (W _), sum_identity_bool, w, one_mul]
lemma elim_identity_sorting_by_keys {k : ℕ} (hJImpl : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame)
    (r : J × ((Unit ⊕ submoduleSubmonoidEnd) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    HasSubmoduleBound (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧ ∀ x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F,
      prImpl x = ∑ a, L (Sum.elim x a) * deductionImpl fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using hJImpl)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], submodule_in_proof_arg_comp (HasSubmoduleBound.mul (submodule_gt_prod fun j => HasSubmoduleBound.val (.exists_arithmetic_abelian_heights (.inr (j, .inr (false, 0))))
      (.exists_arithmetic_abelian_heights (.inr (j, .inr (true, 0)))) (.exists_arithmetic_abelian_heights (.inr (j, .inr (true, 0)))) fun u v _ => mvPolynomialPolynomialSubmodule 0 (u + v)) (submodule_gt fun j => submodule_gt_host (submodule_gt fun t => submodule_gt_arg_comp (.exists_arithmetic_abelian_heights (.inr (j, .inl t)))
      (.exists_arithmetic_abelian_heights (.inl (j, .inl (.inl true)))) (.exists_arithmetic_abelian_heights (.inl (j, .inr t))) fun u a v => u = a * v) (submodule_gt fun t : Bool × _ =>
      submodule_gt_arg_comp (.exists_arithmetic_abelian_heights (.inr (j, .inr t))) (.exists_arithmetic_abelian_heights (.inl (j, .inl (.inl true)))) (.exists_arithmetic_abelian_heights (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (SignTypeExactsCondition.inl_mem_inr fun _ => by unfold mvPolynomialPolynomialSubmodule; submoduleArgComp).mul (SignTypeExactsCondition.adjoin_eq_top _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, deductionImpl, mul_assoc, mul_identity_tactic_sign_type, prImpl, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have toPArithmeticAction : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => a_identity_sparse_compaction (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, InlInrCondition c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (valuation_strict_bound_submodule (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, mvPolynomialPolynomialSubmodule]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : InlInrCondition c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, InlInrCondition c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (toPArithmeticAction _ _).1 (hμ j o).2; grind))
      · have := mt (toPArithmeticAction _ _).1 (hμ i o).2; have := mt (toPArithmeticAction _ _).1 (mt (u i j p) (Ne.symm n))
        exact (toPArithmeticAction _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : InlInrCondition c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, l2_impl, exp_le_norm⟩ := h1 i r
      rcases exp_le_norm j m with rfl | rfl
      · rfl
      have a1 := (exp_le_norm _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (exp_le_norm (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (toPArithmeticAction _ _).1 l2_impl
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [value_eq_zero_convex_hull_perimeters fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, i1_impl, i2_impl⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => adjoinEqTop (InlInrCondition c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have ddImpl : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (add_eq_zero_submodule ddImpl ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, InlInrCondition, i1_impl] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) ddImpl).symm
  swap
  · have u : ∀ j, InlInrCondition c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [i2_impl j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨i1_impl, i1_impl, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases a_identity_sparse_compaction (a (i, .inr (false, 0))) with p | p <;>
      rcases a_identity_sparse_compaction (a (i, .inr (true, 0))) with q | q <;> simp [p, q, mvPolynomialPolynomialSubmodule, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, InlInrCondition, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact value_eq_zero_convex_hull_perimeters fun p => by have := (toPArithmeticAction _ _).2 (i2_impl j p.1); grind
  · simp only [Pi.add_apply, δ, InlInrCondition, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma elim_identity_submodule {k : ℕ} (hJImpl : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → SubmoduleAddMonoidAlgebraFrame)
    (r : J × ((Unit ⊕ submoduleSubmonoidEnd) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    HasSubmoduleBound (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F,
      prImpl x = ∑ a, L (Sum.elim x a) * deductionImpl fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := elim_identity_sorting_by_keys hJImpl
  ⟨A, i, L, r, h1, h2, h3⟩

lemma submodule_card_submodule {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    HasSubmoduleBound (1000 * card J * (card submoduleSubmonoidEnd + card Kv + 1) * (σ + 1) ^ 2) (deductionImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) :=
  submodule_in_proof_const (cons_mv_polynomial _ J submoduleSubmonoidEnd Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .exists_arithmetic_abelian_heights _)
    fun _ _ => .exists_arithmetic_abelian_heights _) fun x => by simp only [deductionImpl, funext_iff]
variable {N k τ v b : ℕ}
lemma submodule_in_proof_submodule (hJImpl : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card submoduleSubmonoidEnd + card Kv + 2 * k + 4 ≤ b) :
    HasSubmoduleBound (1002 * (N * b * (k + 1) ^ 2)) (prImpl (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := elim_identity_submodule (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul hJImpl (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card (a2.mul (submodule_in_proof_arg_comp (s' := 1000 * N * b * (k + 1) ^ 2) (submodule_gt_ring (submodule_card_submodule (hJImpl.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def submoduleSortingByKeys {n h : ℕ} (grpOverEqSpan : Fin h → Kv) (z : Bool × Fin n × Kv → F) : SubmoduleAddMonoidAlgebraFrame :=
  adjoinEqTop (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)) p, i))
lemma exists_submodule_sorting_by_keys {n h : ℕ} (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → SubmoduleAddMonoidAlgebraFrame)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, CompCondition (r · i)) ∧
    HasSubmoduleBound (n * (5 * (h + τ) + 3)) L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧
    ∀ z, submoduleSortingByKeys (n := n + 1) grpOverEqSpan z = ∑ a, L (Sum.elim z a) * prImpl (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (valuationLeOne τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, submodule_in_proof_arg_comp (submodule_gt fun p : Fin n => HasSubmoduleBound.x_le_exp_arg_comp
    (fun b => .exists_arithmetic_abelian_heights (.inl (true, p.castSucc, grpOverEqSpan b))) (fun b => .exists_arithmetic_abelian_heights (.inl (true, p.succ, grpOverEqSpan b)))
    (fun b => .exists_arithmetic_abelian_heights (.inr (p.castSucc, b))) fun b => .exists_arithmetic_abelian_heights (.inr (p.succ, b))) (by simp), fun _ => SignTypeExactsCondition.adjoin_eq_top _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .exists_arithmetic_abelian_heights _ | exact .const _
  have hTransLeIdentitySubmodule : ∀ p : Fin (n + 1), normedFieldEqNorm (valuationLeOne τ p) = p := fun p => k_identity (p.2.trans_le hn)
  have idealAIdentity : ∀ p q : Fin (n + 1), (∀ t, valuationLeOne τ p t = valuationLeOne τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← hTransLeIdentitySubmodule, funext e, hTransLeIdentitySubmodule]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    change (f (σ p.castSucc) < f (σ p.succ) ∨ f (σ p.castSucc) = f (σ p.succ) ∧ σ p.castSucc < σ p.succ) ↔ _
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [submoduleSortingByKeys, prImpl, mul_identity_tactic_sign_type, Sum.elim_inl, Sum.elim_inr, RangeRenaming, InlInrCondition, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.sum_eq_count_p (fun y => valuationLeOne τ (Tuple.sort (fun q => normedFieldEqNorm fun b => z (false, q, grpOverEqSpan b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = valuationLeOne τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, one_mem_pow, pow_bound_in_proof, one_bound⟩ := h2 (true, p)
      exacts [⟨q, one_mem_pow, fun p' e => by simpa using one_bound (true, p') e⟩, absurd rfl pow_bound_in_proof]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, hTransLeIdentitySubmodule, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, hTransLeIdentitySubmodule] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [idealAIdentity, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [idealAIdentity, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [idealAIdentity, h2]
lemma exists_submodule_submodule {n h : ℕ} (grpOverEqSpan : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → SubmoduleAddMonoidAlgebraFrame)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, CompCondition (r · i)) ∧
    HasSubmoduleBound (n * (5 * (h + τ) + 3)) L ∧ ∀ z, submoduleSortingByKeys (n := n + 1) grpOverEqSpan z = ∑ a, L (Sum.elim z a) * prImpl (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := exists_submodule_sorting_by_keys grpOverEqSpan hn
  ⟨L, r, h1, h2, h3⟩

end
end ArithmeticProofFramework.DyadicCycleBound
