-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo ordPadicTensorValuations ordOrdPsum : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordPadicTensorValuations v)] [∀ v, Fintype (ordOrdPsum v)]

def OrdUpdateCondition (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ p : V → (∀ v, EvalElimCondition v × Wo v) → ℝ, (∀ v x, 0 ≤ p v x) ∧
    (∀ v x x', (x v).1 = (x' v).1 → (∀ u, ord u < ord v → x u = x' u) → p v x = p v x') ∧
    (∀ v x, ∑ a : EvalElimCondition v, p v (Function.update x v (a, (x v).2)) ≤ 1) ∧
    ∀ x, |(T x : ℝ)| ≤ Real.exp h * ∏ v, p v x

def ord_ord_psum (S : (∀ v, EvalElimCondition v × Wo v) → ℚ) (T : (∀ v, ordPadicTensorValuations v × ordOrdPsum v) → ℚ)
    (x : ∀ v, (EvalElimCondition v × ordPadicTensorValuations v) × (Wo v × ordOrdPsum v)) : ℚ :=
  S (fun v => ((x v).1.1, (x v).2.1)) * T fun v => ((x v).1.2, (x v).2.2)

def ordInProof (n : ℕ) (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (x : ∀ v, (Fin n → EvalElimCondition v) × (Fin n → Wo v)) : ℚ :=
  ∏ i, T fun v => ((x v).1 i, (x v).2 i)

namespace ProdSumUnusedSectionVarsTheory


private theorem update_identity_ord_psum {X Y : V → Type} (g : ∀ v, X v → Y v) (x : ∀ v, X v) (v : V) (a : X v) :
    (fun w => g w (Function.update x v a w)) = Function.update (fun w => g w (x w)) v (g v a) :=
  funext fun w => Function.apply_update g x v a w

theorem ord_in_proof_eval_elim_condition {S : (∀ v, EvalElimCondition v × Wo v) → ℚ} {T : (∀ v, ordPadicTensorValuations v × ordOrdPsum v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : OrdUpdateCondition S ord h) (hT : OrdUpdateCondition T ord h') : OrdUpdateCondition (ord_ord_psum S T) ord (h + h') := by
  obtain ⟨p, p0, elimOrdPsum, psum, pS⟩ := hS
  obtain ⟨q, q0, hInrOrdPsum, computableGtSumOrdPsum, inrInProof⟩ := hT
  refine ⟨fun v x => p v (fun w => ((x w).1.1, (x w).2.1)) * q v fun w => ((x w).1.2, (x w).2.2),
    fun v x => mul_nonneg (p0 ..) (q0 ..), fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact congrArg₂ _ (elimOrdPsum v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
      (hInrOrdPsum v _ _ (by simp only [h1]) fun u hu => by simp only [h2 u hu])
  · simp only [update_identity_ord_psum (X := fun w => (EvalElimCondition w × ordPadicTensorValuations w) × (Wo w × ordOrdPsum w)) fun w a => (a.1.1, a.2.1),
      update_identity_ord_psum (X := fun w => (EvalElimCondition w × ordPadicTensorValuations w) × (Wo w × ordOrdPsum w)) fun w a => (a.1.2, a.2.2)]
    simp only [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => q0 ..) (psum v _)).trans (computableGtSumOrdPsum v _)
  · rw [ord_ord_psum, Rat.cast_mul, abs_mul, Real.exp_add, prod_mul_distrib, mul_mul_mul_comm]
    exact mul_le_mul (pS _) (inrInProof _) (abs_nonneg _) ((abs_nonneg _).trans (pS _))

theorem ord_in_proof_padic_tensor_valuations {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (n : ℕ) :
    OrdUpdateCondition (ordInProof n T) ord (n * h) := by
  obtain ⟨p, p0, elimOrdPsum, psum, idealMvPolynomialOrdPsum⟩ := hT
  refine ⟨fun v x => ∏ i, p v fun w => ((x w).1 i, (x w).2 i), fun v x => prod_nonneg fun _ _ => p0 ..,
    fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · exact prod_congr rfl fun i _ => elimOrdPsum v _ _ (congrFun h1 i) fun u hu => by simp only [h2 u hu]
  · have e (i : Fin n) := update_identity_ord_psum (X := fun w => (Fin n → EvalElimCondition w) × (Fin n → Wo w)) fun w a => (a.1 i, a.2 i)
    simp only [e]
    rw [← Fintype.prod_sum fun i a => p v (Function.update (fun w => ((x w).1 i, (x w).2 i)) v (a, (x v).2 i))]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => p0 ..) fun i _ => psum v _
  · rw [ordInProof, Rat.cast_prod, abs_prod, Real.exp_nat_mul, prod_comm, ← Fin.prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => idealMvPolynomialOrdPsum _

section jump_iterate_vojtaConst_le_ack
variable (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (ord : V → ℕ)

open Classical in
private def eNNRealLeMetric (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : ℝ := ∑ x' with ∀ u, ord u < k → x' u = x u, |(T x' : ℝ)|

private theorem ord_nonneg (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : 0 ≤ eNNRealLeMetric T ord k x :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem ord_identity {k k' : ℕ} {x y : ∀ v, EvalElimCondition v × Wo v} (hk : ∀ u, ord u < k ↔ ord u < k')
    (h : ∀ u, ord u < k → x u = y u) : eNNRealLeMetric T ord k x = eNNRealLeMetric T ord k' y := by
  classical
  unfold eNNRealLeMetric
  refine sum_congr (filter_congr fun x' _ => forall_congr' fun u => ?_) fun _ _ => rfl
  rw [← hk]
  exact forall_congr' fun hu => by rw [h u hu]

private theorem ord_bound_private (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : eNNRealLeMetric T ord (k + 1) x ≤ eNNRealLeMetric T ord k x := by
  refine sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  exact fun u hu => hx' u (Nat.lt_succ_of_lt hu)

private theorem ord_bound_ord_psum (v : V) (x : ∀ v, EvalElimCondition v × Wo v) :
    ∑ a : EvalElimCondition v, eNNRealLeMetric T ord (ord v + 1) (Function.update x v (a, (x v).2)) ≤ eNNRealLeMetric T ord (ord v) x := by
  classical
  rw [eNNRealLeMetric, ← sum_fiberwise _ fun x' : ∀ v, EvalElimCondition v × Wo v => (x' v).1]
  refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _
  simp only [mem_filter, mem_univ, true_and] at hx' ⊢
  refine ⟨fun u hu => ?_, by simp [hx' v (Nat.lt_succ_self _)]⟩
  rw [hx' u (Nat.lt_succ_of_lt hu), Function.update_of_ne (ne_of_apply_ne ord hu.ne)]

private theorem ord_bound_padic_tensor_valuations (k : ℕ) (x : ∀ v, EvalElimCondition v × Wo v) : |(T x : ℝ)| ≤ eNNRealLeMetric T ord k x :=
  single_le_sum (f := fun x' => |(T x' : ℝ)|) (fun _ _ => abs_nonneg _) (by simp)

variable {T ord}

theorem ord_in_proof_ord_psum (hordImpl : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : OrdUpdateCondition T ord h := by
  let p : V → (∀ v, EvalElimCondition v × Wo v) → ℝ := fun v x =>
    if v = t then 1 else eNNRealLeMetric T ord (ord v + 1) x / eNNRealLeMetric T ord (ord v) x
  have p0 (v x) : 0 ≤ p v x := by
    simp only [p]
    split_ifs
    exacts [zero_le_one, div_nonneg (ord_nonneg ..) (ord_nonneg ..)]
  refine ⟨p, p0, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hvImpl : v = t
    · simp only [p, hvImpl, ite_true]
    have := hW v hvImpl
    have h3 : ∀ u, ord u < ord v + 1 → x u = x' u := fun u hu => by
      rcases (Nat.le_of_lt_succ hu).eq_or_lt with e | e
      · obtain rfl := hordImpl e
        exact Prod.ext h1 (Subsingleton.elim ..)
      · exact h2 u e
    simp only [p, ord_identity T ord (fun _ => Iff.rfl) h2, ord_identity T ord (fun _ => Iff.rfl) h3]
  · by_cases hvImpl : v = t
    · subst hvImpl
      simpa [p] using Fintype.card_le_one_iff_subsingleton.2 ‹_›
    have e (a : EvalElimCondition v) : eNNRealLeMetric T ord (ord v) (Function.update x v (a, (x v).2)) = eNNRealLeMetric T ord (ord v) x :=
      ord_identity T ord (fun _ => Iff.rfl) fun u hu => Function.update_of_ne (ne_of_apply_ne ord hu.ne) ..
    simp only [p, hvImpl, ite_false, e, ← sum_div]
    exact div_le_one_of_le₀ (ord_bound_ord_psum T ord v x) (ord_nonneg ..)
  have addLeMultiplicative : ∀ k, ord t + 1 ≤ k → eNNRealLeMetric T ord k x ≤ Real.exp h * ∏ v with ord v < k, p v x := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base =>
      have only (v : V) : ord v < ord t + 1 ↔ v = t :=
        ⟨fun hvImpl => by_contra fun hNeInProof => (ht v hNeInProof).not_ge (Nat.le_of_lt_succ hvImpl), fun e => e ▸ Nat.lt_succ_self _⟩
      rw [prod_eq_one fun v hvImpl => ite_eq_left ((only v).1 (mem_filter.1 hvImpl).2), mul_one]
      refine le_trans (le_of_eq ?_) (hh (x t))
      exact sum_congr (by ext x'; simp [only]) fun _ _ => rfl
    | succ k hk ih =>
      by_cases hvImpl : ∃ v, ord v = k
      · obtain ⟨v, rfl⟩ := hvImpl
        have hvt : v ≠ t := fun e => by simp [e] at hk
        have hs : (univ.filter fun u => ord u < ord v + 1) = insert v (univ.filter fun u => ord u < ord v) := by
          ext u
          simp [le_iff_eq_or_lt, hordImpl.eq_iff]
        rw [hs, prod_insert (by simp), mul_left_comm]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (p0 v x))
        simp only [p, hvt, ite_false]
        rcases (ord_nonneg T ord (ord v) x).eq_or_lt with e | e
        · rw [← e, mul_zero]
          exact e ▸ ord_bound_private T ord (ord v) x
        · rw [div_mul_cancel₀ _ e.ne']
      · have statement_eq_proof_type (u : V) : ord u < k + 1 ↔ ord u < k := by
          have := not_exists.1 hvImpl u
          omega
        simp only [statement_eq_proof_type]
        exact (ord_bound_private T ord k x).trans ih
  obtain ⟨k, hk⟩ := Finite.exists_le ord
  have := (ord_bound_padic_tensor_valuations T ord _ x).trans (addLeMultiplicative (k + 1) (Nat.succ_le_succ (hk t)))
  rwa [filter_true_of_mem fun v _ => Nat.lt_succ_of_le (hk v)] at this

end jump_iterate_vojtaConst_le_ack
end ProdSumUnusedSectionVarsTheory
end ArithmeticProofFramework.FlatRealization
