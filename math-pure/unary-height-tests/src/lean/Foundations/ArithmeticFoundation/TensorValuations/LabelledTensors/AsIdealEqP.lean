-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.OfIsomorphic
public import ArithmeticFoundation.TensorValuations.LabelledTensors.ZeroLocusNeEval

@[expose] public section

open Finset Polynomial

namespace ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

noncomputable def hcoeffInProof (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def asIdealEqP (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem nat_degree_bound_as_ideal_eq_p (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (hcoeffInProof A T x).natDegree ≤ asIdealEqP A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun v _ => ?_)
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem eval_identity_as_ideal_eq_p (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (hcoeffInProof A T x).eval t = applyTensorMaps (fun v a b => (A v a b).eval t) T x := by
  simp only [hcoeffInProof, applyTensorMaps, eval_finsetSum, eval_mul, eval_prod, eval_C]

theorem coeff_identity_as_ideal_eq_p {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose r hr using fun i => X_pow_dvd_iff.2 (hp i)
  have h0 : ∀ i, (p i).coeff e = (r i).coeff 0 := fun i => by
    rw [hr i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp only [h0]
  simp only [hr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]

omit [∀ v, Fintype (X v)] in
theorem mul_identity_as_ideal_eq_p (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyTensorMaps (fun v a b => (if v = o then c else 1) * B v a b) T x = c * applyTensorMaps B T x := by
  simp only [applyTensorMaps, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]

theorem eval_gt_as_ideal_eq_p {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : PolynomialCoeffCondition A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    tensorPower n S x = ∑ j : Fin (asIdealEqP A * n + 1), (zeroLocusNeEval j).coeff (e * n) *
      applyTensorMaps (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (existsIdealMvPolynomial j)) (tensorPower n T) x := by
  have hlowImpl : ∀ i : Fin n, ∀ d < e, (hcoeffInProof A T fun v => x v i).coeff d = 0 := fun i d hd =>
    (h _ d hd.le).trans (ite_eq_right hd.ne)
  have htop : ∀ i : Fin n, (hcoeffInProof A T fun v => x v i).coeff e = S fun v => x v i := fun i =>
    (h _ e le_rfl).trans (ite_eq_left rfl)
  have hdegImpl : (∏ i : Fin n, hcoeffInProof A T fun v => x v i).natDegree < asIdealEqP A * n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => nat_degree_bound_as_ideal_eq_p A T _).trans ?_
    simp [mul_comm]
  have hcoeff := coeff_identity_zero_locus_ne_eval _ hdegImpl (e * n)
  rw [coeff_identity_as_ideal_eq_p _ hlowImpl] at hcoeff
  simp only [htop, eval_prod, eval_identity_as_ideal_eq_p] at hcoeff
  refine hcoeff.trans (sum_congr rfl fun j _ => ?_)
  rw [integral_identity_labelled_tensors, ← integral_identity_decidable_eq (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (existsIdealMvPolynomial j))]
  rfl

end ArithmeticProofFramework.ProdIteEqNatDegreeProdLeTheory
