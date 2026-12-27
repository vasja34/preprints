-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.NodeDiteEqRight
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.OrdPsum
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.SumEquivGt
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.Pattern

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {EvalElimCondition Wo ordPadicTensorValuations ordOrdPsum : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (ordPadicTensorValuations v)] [∀ v, Fintype (ordOrdPsum v)]

theorem OrdUpdateCondition.ord_ord_psum {S : (∀ v, EvalElimCondition v × Wo v) → ℚ} {T : (∀ v, ordPadicTensorValuations v × ordOrdPsum v) → ℚ} {ord : V → ℕ} {h h' : ℝ}
    (hS : OrdUpdateCondition S ord h) (hT : OrdUpdateCondition T ord h') : OrdUpdateCondition (ord_ord_psum S T) ord (h + h') :=
  ProdSumUnusedSectionVarsTheory.ord_in_proof_eval_elim_condition hS hT

theorem OrdUpdateCondition.ord_in_proof {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (n : ℕ) :
    OrdUpdateCondition (ordInProof n T) ord (n * h) :=
  ProdSumUnusedSectionVarsTheory.ord_in_proof_padic_tensor_valuations hT n

theorem ord_in_proof_ord_psum {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {ord : V → ℕ} (hordImpl : Function.Injective ord) (t : V)
    (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (EvalElimCondition t)] (hW : ∀ v ≠ t, Subsingleton (Wo v)) {h : ℝ}
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) : OrdUpdateCondition T ord h :=
  ProdSumUnusedSectionVarsTheory.ord_in_proof_ord_psum hordImpl t ht hW hh

variable {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, EvalElimCondition v) × Fin R) → ℚ}

theorem integral_in_proof_polynomial_le_card (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ) := fun x => by
  rw [ProdSumUnusedSectionVarsTheory.sum_congr_prod_comm_eq]
  simpa using ProdSumUnusedSectionVarsTheory.sum_identity_det_eq_univ (N := 1) (e := fun _ => 0) (fun q a v i => ((a i).1 v, u q a i v)) hθ
    (fun _ w => by simpa using hT.finrank_eq_submodule ν w) x

theorem exp_bound_polynomial_le_card {ord : V → ℕ} {h : ℝ} (hT : OrdUpdateCondition T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) : |((((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [ProdSumUnusedSectionVarsTheory.ord_sum_congr_eq]
  refine (ProdSumUnusedSectionVarsTheory.exp_card (hT.ord_in_proof ν) (by positivity) _ hθ (fun _ => ProdSumUnusedSectionVarsTheory.sum_equiv_gt) _).trans ?_
  have nodes : ((R : ℝ) ^ ν) ^ m ^ Fintype.card V ≤ (R ^ ν) ^ (m + 1) ^ Fintype.card V :=
    pow_le_pow_right₀ (one_le_pow₀ hR') (Nat.pow_le_pow_left m.le_succ _)
  refine (mul_le_mul_of_nonneg_left nodes (by positivity)).trans_eq ?_
  rw [← mul_pow, Real.exp_nat_mul, ← mul_pow, ← pow_mul, ← Real.exp_log (zero_lt_one.trans_le hR'), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_exp]
  push_cast
  rfl


theorem polynomial_le_card_padic_tensor_valuations (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, EvalElimCondition v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (labelledTensor Y y) ≤ F.val (labelledTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ, Integral a ∧ (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (labelledTensor a fun s => nodeNodeDiteEqRight y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (labelledTensor T y) + Flat.vleft y * Real.log 4 - κ * η) +
            (Flat.vleft fun s : LeadInlCarrier V m => nodeNodeDiteEqRight y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  set E := T - Y with hE
  have zeroRe : T = Y + E := (add_sub_cancel Y T).symm
  have hIsIntegralEqByPolynomialLeCard : Integral E := fun x => let ⟨n, hn⟩ := hN x; ⟨N * n, by simpa [hE] using hn⟩
  let M : ℝ := ∑ x, (|(Y x : ℝ)| + |(E x : ℝ)|)
  have hM (x) : |(Y x : ℝ)| + |(E x : ℝ)| ≤ M :=
    single_le_sum (f := fun x => |(Y x : ℝ)| + |(E x : ℝ)|) (fun _ _ => by positivity) (mem_univ x)
  let C : ℝ := Fintype.card ((∀ v, EvalElimCondition v) × Fin R)
  let D : ℝ := C ^ m ^ Fintype.card V * (2 * M) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨ProdSumUnusedSectionVarsTheory.evalEqMulPattern Y E (fun q a v i => ((a i).1 v, u q a i v)) θ
    (κ * (ν * (m + 1) ^ Fintype.card V)), ProdSumUnusedSectionVarsTheory.integral_in_proof_pattern _ hθ hY hIsIntegralEqByPolynomialLeCard _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (ProdSumUnusedSectionVarsTheory.card_bound_pattern _ hθ hM (by positivity) _ x).trans ?_
    rw [mul_comm _ (ν : ℝ), Real.exp_nat_mul, Real.exp_log (by positivity), Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ← pow_mul, mul_comm ν, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) ν
  · rw [ProdSumUnusedSectionVarsTheory.sum_congr_prod_comm_eq, show tensorPower ν T = tensorPower ν (Y + E) from congrArg _ zeroRe]
    refine ProdSumUnusedSectionVarsTheory.exists_sum_apply_sum_sub_distrib _ hθ hY hN ?_ x
    have := Nat.floor_le (a := (1 - κ) * (ν * (m + 1) ^ Fintype.card V))
      (mul_nonneg (sub_nonneg.2 hκ.2) (by positivity))
    linarith
  · have hg : 0 ≤ F.g y * Real.log 2 := mul_nonneg (F.value_nonneg_label_space_geometry y) (Real.log_nonneg one_le_two)
    refine (ProdSumUnusedSectionVarsTheory.polynomial_le_card_pattern _ F y (β := F.val (labelledTensor T y) + F.g y * Real.log 2) hη (fun h => by linarith [hF h])
      (ProdSumUnusedSectionVarsTheory.polynomial_bound_uniform_mordell_count_sharp_eq_root F.toTensorValuation y fun h => by linarith [hF h]) ha).trans_eq ?_
    rw [ProdSumUnusedSectionVarsTheory.flat_identity_pattern, ProdSumUnusedSectionVarsTheory.flat_identity_pattern, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end ArithmeticProofFramework.FlatRealization
