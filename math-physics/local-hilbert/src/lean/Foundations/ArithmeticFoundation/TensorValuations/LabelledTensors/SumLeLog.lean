-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.ProtectedPadicValRat
import ArithmeticFoundation.TensorValuations.LabelledTensors.ZeroLocusNeEval

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s a : ℝ} (hG0Impl : 0 < G)
include hG0Impl



private theorem padic_val_rat_bound_sum_le_log {x : ∀ v, X v} (hx : S x ≠ 0) :
    -(padicValRat ℓ (S x) : ℝ) ≤ sInfLog F ℓ G S y :=
  le_of_forall_gt_imp_ge_of_dense fun _ hr => (exists_lt_of_cs_inf_lt_log_exp hG0Impl (Function.ne_iff.2 ⟨x, hx⟩) hr).padic_val_rat_le_r hG0Impl hx

private theorem padic_val_rat_bound_labelled_tensors {x : ∀ v, X v} (hx : S x ≠ 0) {n : ℕ} (hn : 0 < n) :
    -(padicValRat ℓ (S x) : ℝ) ≤ sInfLog F ℓ G (tensorPower n S) y / n := by
  have hp : (tensorPower n S fun v _ => x v) = S x ^ n := by simp [tensorPower]
  have := padic_val_rat_bound_sum_le_log (F := F) (ℓ := ℓ) (y := y) hG0Impl (hp ▸ pow_ne_zero n hx : (tensorPower n S fun v _ => x v) ≠ 0)
  rw [hp, padicValRat.pow] at this
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  push_cast at this
  linarith

private theorem subadditive_gt (h0 : S ≠ 0) : Subadditive fun n => sInfLog F ℓ G (tensorPower n S) y := fun m n => by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := exists_lt_of_cs_inf_lt_log_exp (F := F) (ℓ := ℓ) (y := y) hG0Impl (value_ne_zero_node_gt_add h0 m) (lt_add_of_pos_right _ (half_pos hε))
  have hn := exists_lt_of_cs_inf_lt_log_exp (F := F) (ℓ := ℓ) (y := y) hG0Impl (value_ne_zero_node_gt_add h0 n) (lt_add_of_pos_right _ (half_pos hε))
  linarith [((hm.kronecker_map_eq_trace hG0Impl hn).finrank_bound_protected_padic_val_rat hG0Impl (single_eq_mul S m n).1).r_bound_protected_padic_val_rat hG0Impl (value_ne_zero_node_gt_add h0 _)]

private theorem tendsto_gt_at_top_sum_le_log (h0 : S ≠ 0) :
    Tendsto (fun n : ℕ => sInfLog F ℓ G (tensorPower n S) y / n) atTop (𝓝 (rankClosure F ℓ G S y)) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hb : BddBelow (Set.range fun n : ℕ => sInfLog F ℓ G (tensorPower n S) y / n) := by
    refine ⟨min 0 (-(padicValRat ℓ (S x) : ℝ)), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact (min_le_right _ _).trans (padic_val_rat_bound_labelled_tensors hG0Impl hx hn)
  convert (subadditive_gt hG0Impl h0).tendsto_lim hb
  rw [rankClosure, Subadditive.lim]
  congr 1
  ext r
  exact ⟨fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩, fun ⟨n, hn, hr⟩ => ⟨n, hn, hr.symm⟩⟩

theorem at_top_in_proof_sum_le_log (h0 : S ≠ 0) (h : rankClosure F ℓ G S y < a) :
    ∀ᶠ n : ℕ in atTop, ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a) := by
  filter_upwards [(tendsto_gt_at_top_sum_le_log hG0Impl h0).eventually_lt_const h, eventually_gt_atTop 0] with n hn hn0Impl
  exact exists_lt_of_cs_inf_lt_log_exp hG0Impl (value_ne_zero_node_gt_add h0 n) ((div_lt_iff₀' (by exact_mod_cast hn0Impl)).1 hn)

theorem mul_pos_sum_le_log (h0 : S ≠ 0) (h : rankClosure F ℓ G S y < a) : ∃ n : ℕ, 0 < n ∧ ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a) :=
  ((eventually_gt_atTop 0).and (at_top_in_proof_sum_le_log hG0Impl h0 h)).exists

theorem ExpPolynomialCondition.mul_le_r {n : ℕ} (h : ExpPolynomialCondition F ℓ G y (tensorPower n S) r) (h0 : S ≠ 0) : n * rankClosure F ℓ G S y ≤ r := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [tensorPower] using h.padic_val_rat_le_r hG0Impl (x := fun _ => Fin.elim0) (by simp [tensorPower])
  rw [← le_div_iff₀' (by exact_mod_cast hn)]
  refine csInf_le_of_le ⟨-(padicValRat ℓ (S x) : ℝ), ?_⟩ ⟨n, hn, rfl⟩ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact padic_val_rat_bound_labelled_tensors hG0Impl hx hk
  · exact div_le_div_of_nonneg_right (h.r_bound_protected_padic_val_rat hG0Impl (value_ne_zero_node_gt_add h0 n)) n.cast_nonneg

theorem ExpPolynomialCondition.m_bound_sum_le_log {n : ℕ} (h : ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a)) (h0 : S ≠ 0) (hn : 0 < n) :
    rankClosure F ℓ G S y ≤ a :=
  le_of_mul_le_mul_left (h.mul_le_r hG0Impl h0) (by exact_mod_cast hn)

private theorem valuation_identity_sum_le_log (h : ∀ᶠ n : ℕ in atTop, ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a)) :
    ∃ K : ℝ, ∀ n : ℕ, ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * a + K) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  choose r hr using fun n : ℕ => ExpPolynomialCondition.exists_protected (F := F) (ℓ := ℓ) (G := G) (y := y) (tensorPower n S)
  obtain ⟨K, hK⟩ := Finite.exists_le fun n : Fin N => r n - n * a
  refine ⟨max K 0, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hr n).mono hG0Impl (by linarith [hK ⟨n, hn⟩, le_max_left K 0])
  · exact (hN n hn).mono hG0Impl (by linarith [le_max_right K 0])

private theorem integral_gt_sum {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → (∀ v, X v) → ℚ} {K : ι → ℝ}
    (h : ∀ i (n : ℕ), ExpPolynomialCondition F ℓ G y (tensorPower n (T i)) (n * a + K i)) {n : ℕ} (u : Fin n → ι) :
    ExpPolynomialCondition F ℓ G y (integralInProof fun k => T (u k)) (n * a + ∑ i, K i) := by
  let e (i : ι) := Fintype.equivFin {k // u k = i}
  have hcard : ∑ i, Fintype.card {k // u k = i} = n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv u), Fintype.card_fin]
  have h1 := ExpPolynomialCondition.integral_in_proof hG0Impl fun i => h i (Fintype.card {k // u k = i})
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, hcard] at h1
  refine h1.finrank_bound_protected_padic_val_rat hG0Impl (MaxCondition.sub' (fun v x i j => x ((e i).symm j)) fun x => ?_)
  rw [integralInProof, integralInProof, ← Fintype.prod_fiberwise u]
  refine prod_congr rfl fun i _ => ?_
  rw [tensorPower, ← (e i).symm.prod_comp]
  exact prod_congr rfl fun j _ => by rw [((e i).symm j).2]

theorem sum_le_log_labelled_tensors {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) (h : ∀ i, T i ≠ 0 → rankClosure F ℓ G (T i) y ≤ s)
    (h0 : ∑ i, T i ≠ 0) : rankClosure F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  classical
  obtain ⟨i₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have logHeightLeFinrank (i : ι) : ∀ᶠ n : ℕ in atTop, ExpPolynomialCondition F ℓ G y (tensorPower n (T i)) (n * (s + ε)) := by
    by_cases hi : T i = 0
    · filter_upwards [eventually_gt_atTop 0] with n hn
      rw [show tensorPower n (T i) = 0 from funext fun _ => by simp [tensorPower, hi, hn.ne']]
      exact ExpPolynomialCondition.aeval_iff _
    · exact at_top_in_proof_sum_le_log hG0Impl hi ((h i hi).trans_lt (lt_add_of_pos_right _ hε))
  choose K hK using fun i => valuation_identity_sum_le_log hG0Impl (logHeightLeFinrank i)
  refine ProdIteEqNatDegreeProdLeTheory.a_le_b_zero_locus_ne_eval (c := ∑ i, K i) fun n => ExpPolynomialCondition.mul_le_r hG0Impl ?_ h0
  rw [show tensorPower n (∑ i, T i) = ∑ u : Fin n → ι, integralInProof fun k => T (u k) from
    funext fun z => by simp only [tensorPower, integralInProof, Finset.sum_apply, Fintype.prod_sum]]
  refine ExpPolynomialCondition.mpr_in_proof (fun u => integral_gt_sum hG0Impl hK u) (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    ← Real.exp_log (pow_pos hc n), ← Real.exp_add, Real.log_pow]
  congr 1
  field_simp
  ring

end ArithmeticProofFramework.FlatRealization
