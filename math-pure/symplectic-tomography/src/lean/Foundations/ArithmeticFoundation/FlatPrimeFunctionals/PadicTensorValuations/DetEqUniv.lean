-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.NodeDiteEqRight
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.OrdPsum

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory

variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def diteEqRight (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) (t : V → Fin (m + 1)) (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, castSuccSucc q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def detEqUniv (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (diteEqRight r z x t)

theorem dite_eq_left_eq (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) (q : V → Fin m) (v : V) :
    diteEqRight r z x (castSuccSucc q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, castSuccSucc q' v = castSuccSucc q v := ⟨q, rfl⟩
  rw [diteEqRight, dite_eq_left h, injective_in_proof_node_dite_eq_right v h.choose_spec]

theorem dite_eq_right_eq (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) (s : LeadInlCarrier V m) :
    diteEqRight r z x s.1.1 s.1.2 = x s :=
  dite_eq_right s.2

theorem update_identity_det_eq_univ (z : (V → Fin m) → A) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) {q : V → Fin m} (a : A)
    {t : V → Fin (m + 1)} {v : V} (h : castSuccSucc q v ≠ t) :
    diteEqRight r (Function.update z q a) x t v = diteEqRight r z x t v := by
  by_cases ht : ∃ q' : V → Fin m, castSuccSucc q' v = t
  · obtain ⟨q', rfl⟩ := ht
    rw [dite_eq_left_eq, dite_eq_left_eq, Function.update_of_ne fun e => h (by rw [e])]
  · rw [diteEqRight, diteEqRight, dite_eq_right ht, dite_eq_right ht]

theorem sum_apply_prod_sum_gt {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    detEqUniv r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, detEqUniv r θ fun t => G (c t) := by
  funext x
  simp only [detEqUniv, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem value_ne_zero_det_eq_univ {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : detEqUniv r θ G ≠ 0) (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun e => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun e _), mul_zero]

variable {θ}

theorem cast_sum_abs_sum_le_sum_abs (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) :
    |(detEqUniv r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (diteEqRight r z x t) : ℝ)| := by
  rw [detEqUniv, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [Rat.cast_mul, abs_mul, Rat.cast_prod, Rat.cast_prod, abs_prod, abs_prod]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with e | e <;> simp [e]

theorem sum_identity_det_eq_univ (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} {N : ℕ}
    {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n) (x : ∀ s : LeadInlCarrier V m, Ξ s.1.2) :
    ∃ n : ℤ, detEqUniv r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hIcoMembership (q a) : ∃ k : ℤ, θ q a = k := by
    rcases hθ q a with e | e
    exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  choose k hk using hIcoMembership
  refine ⟨∑ z : (V → Fin m) → A, (∏ q, k q (z q)) * ∏ t, n t (diteEqRight r z x t), ?_⟩
  simp only [detEqUniv, hn, hk, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum,
    mul_left_comm]

variable {EvalElimCondition Wo : V → Type} [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] {R ν : ℕ} (T : (∀ v, EvalElimCondition v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → ℚ)

theorem sum_congr_prod_comm_eq : ((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ =
    detEqUniv (Ξ := fun v => Fin ν → EvalElimCondition v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ fun _ => tensorPower ν T := by
  funext x
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold diteEqRight
  split_ifs <;> rfl

theorem ord_sum_congr_eq (x) : ((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ x =
    detEqUniv (Ξ := fun v => (Fin ν → EvalElimCondition v) × (Fin ν → Wo v)) (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => ordInProof ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold diteEqRight
  split_ifs <;> rfl

end ArithmeticProofFramework.FlatRealization.ProdSumUnusedSectionVarsTheory
