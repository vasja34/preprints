-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PadicNormDvdIffNormLe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]



def ExpPolynomialCondition (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) (r : ℝ) : Prop :=
  ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ), (∀ j, PadicNormCondition ℓ (m j) (t j)) ∧ T = ∑ j, t j ∧
    ∑ j, Real.exp ((F.val (labelledTensor (t j) y) - m j) / G) ≤ Real.exp (r / G)

variable {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {r s : ℝ}

theorem sum_identity_hg0_impl {ι : Type} [Fintype ι] (S : (∀ v, X v) → ℚ) (t : ι → (∀ v, Y v) → ℚ) :
    tensorKroneckerProduct S (∑ j, t j) = ∑ j, tensorKroneckerProduct S (t j) := funext fun z => by simp [tensorKroneckerProduct, mul_sum]

theorem sum_identity_protected_padic_val_rat {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    tensorKroneckerProduct (∑ j, t j) T = ∑ j, tensorKroneckerProduct (t j) T := funext fun z => by simp [tensorKroneckerProduct, sum_mul]

namespace ExpPolynomialCondition

theorem equiv_fin_sum_comp {ι : Type} [Fintype ι] (t : ι → (∀ v, X v) → ℚ) (m : ι → ℤ) (h : ∀ j, PadicNormCondition ℓ (m j) (t j))
    (hr : ∑ j, Real.exp ((F.val (labelledTensor (t j) y) - m j) / G) ≤ Real.exp (r / G)) : ExpPolynomialCondition F ℓ G y (∑ j, t j) r := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_, fun j => t (e j), fun j => m (e j), fun j => h _, (e.sum_comp t).symm,
    (e.sum_comp fun j => Real.exp ((F.val (labelledTensor (t j) y) - m j) / G)).trans_le hr⟩

theorem aeval_iff (r : ℝ) : ExpPolynomialCondition F ℓ G y (0 : (∀ v, X v) → ℚ) r :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, by simpa using (Real.exp_pos _).le⟩

theorem derivative_eq_hahn_series {m : ℤ} (h : PadicNormCondition ℓ m S) : ExpPolynomialCondition F ℓ G y S (F.val (labelledTensor S y) - m) :=
  ⟨1, fun _ => S, fun _ => m, fun _ => h, by simp, by simp⟩

theorem exists_protected (S : (∀ v, X v) → ℚ) : ∃ r, ExpPolynomialCondition F ℓ G y S r :=
  let ⟨_, hm⟩ := exists_exists_ge_padic_val_rat (ℓ := ℓ) S
  ⟨_, derivative_eq_hahn_series hm⟩

theorem mpr_in_proof {ι : Type} [Fintype ι] {x : ι → (∀ v, X v) → ℚ} {w : ι → ℝ} (h : ∀ i, ExpPolynomialCondition F ℓ G y (x i) (w i))
    (hr : ∑ i, Real.exp (w i / G) ≤ Real.exp (r / G)) : ExpPolynomialCondition F ℓ G y (∑ i, x i) r := by
  choose J t m hm ht hw using h
  have hx : ∑ i, x i = ∑ p : Σ i, Fin (J i), t p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => ht i
  rw [hx]
  refine equiv_fin_sum_comp _ (fun p => m p.1 p.2) (fun p => hm _ _) (le_trans ?_ hr)
  rw [Fintype.sum_sigma]
  exact sum_le_sum fun i _ => hw i

variable (hG0Impl : 0 < G)
include hG0Impl

theorem mono (h : ExpPolynomialCondition F ℓ G y S r) (hr : r ≤ s) : ExpPolynomialCondition F ℓ G y S s :=
  let ⟨J, t, m, hm, ht, hw⟩ := h
  ⟨J, t, m, hm, ht, hw.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hr hG0Impl.le))⟩

theorem map (L : ((∀ v, Y v) → ℚ) → (∀ v, X v) → ℚ) (hL : ∀ J (t : Fin J → _), L (∑ j, t j) = ∑ j, L (t j))
    {k : ℤ} {c : ℝ} (hk : ∀ m t, PadicNormCondition ℓ m t → PadicNormCondition ℓ (m + k) (L t))
    (hc : ∀ t, F.val (labelledTensor (L t) y) ≤ F.val (labelledTensor t y) + c) (h : ExpPolynomialCondition F ℓ G y T r) :
    ExpPolynomialCondition F ℓ G y (L T) (r + (c - k)) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  refine ⟨J, fun j => L (t j), fun j => m j + k, fun j => hk _ _ (hm j), hL J t, ?_⟩
  rw [add_div, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  refine div_le_div_of_nonneg_right ?_ hG0Impl.le
  push_cast
  linarith [hc (t j)]

theorem finrank_bound_protected_padic_val_rat (h : MaxCondition S T) (hT : ExpPolynomialCondition F ℓ G y T r) : ExpPolynomialCondition F ℓ G y S r := by
  obtain ⟨A, hA⟩ := h
  rw [show S = applyTensorMaps (fun v a b => (A v a b : ℚ)) T from funext hA]
  simpa using hT.map hG0Impl (applyTensorMaps fun v a b => (A v a b : ℚ)) (fun _ => sum_identity_hres _ _) (k := 0) (c := 0)
    (fun m t h => by simpa using h.max_in_proof_padic_norm_dvd_iff_norm_le A) fun t => by simpa using F.finrank_bound ⟨_, fun _ => rfl⟩ y

theorem smul (c : ℚ) (h : ExpPolynomialCondition F ℓ G y S r) : ExpPolynomialCondition F ℓ G y (c • S) (r - padicValRat ℓ c) := by
  by_cases hc : c = 0
  · simpa [hc] using aeval_iff r
  simpa [sub_eq_add_neg] using h.map hG0Impl (c • ·) (fun _ _ => smul_sum) (c := 0) (fun m t h => h.smul c)
    fun t => by simp [F.smul hc]

protected theorem kronecker_map_eq_trace (hS : ExpPolynomialCondition F ℓ G y S r) (hT : ExpPolynomialCondition F ℓ G y T s) : ExpPolynomialCondition F ℓ G y (tensorKroneckerProduct S T) (r + s) := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := hS
  rw [sum_identity_protected_padic_val_rat]
  refine mpr_in_proof (w := fun j => s + (F.val (labelledTensor (t j) y) - m j)) (fun j => ?_) ?_
  · exact hT.map hG0Impl (tensorKroneckerProduct (t j)) (fun _ => sum_identity_hg0_impl _) (fun k u hu => add_comm (m j) k ▸ (hm j).kronecker_map_eq_trace hu)
      fun u => (F.mul_le_max _ _ y).trans_eq (add_comm _ _)
  · simp only [add_div, Real.exp_add, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le

theorem finrank_bound_sub (h : ∀ x, S x = 1) : ExpPolynomialCondition F ℓ G y S 0 := by
  have h1 : ExpPolynomialCondition F ℓ G y (tensorPower 0 S) 0 := by
    simpa [F.pow] using derivative_eq_hahn_series (F := F) (G := G) (y := y)
      (PadicNormCondition.map_ne_zero_pow_ne_zero (ℓ := ℓ) (S := tensorPower 0 S) fun _ => ⟨1, by simp [tensorPower]⟩)
  exact h1.finrank_bound_protected_padic_val_rat hG0Impl (MaxCondition.sub' (fun _ _ => Fin.elim0) fun x => by simp [h, tensorPower])

private theorem exp_integral {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, ExpPolynomialCondition F ℓ G y (T i) (r i)) (s : Finset ι) :
    ExpPolynomialCondition F ℓ G y (fun z : ∀ v, ∀ i, X i v => ∏ i ∈ s, T i fun v => z v i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => exact finrank_bound_sub hG0Impl fun _ => prod_empty
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact ((h j).kronecker_map_eq_trace hG0Impl ih).finrank_bound_protected_padic_val_rat hG0Impl (MaxCondition.sub' (fun _ x => (x j, x)) fun z => prod_insert hj)

protected theorem integral_in_proof {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} {r : ι → ℝ} (h : ∀ i, ExpPolynomialCondition F ℓ G y (T i) (r i)) :
    ExpPolynomialCondition F ℓ G y (integralInProof T) (∑ i, r i) := exp_integral hG0Impl h univ

protected theorem finrank_eq_submodule (h : ExpPolynomialCondition F ℓ G y S r) (n : ℕ) : ExpPolynomialCondition F ℓ G y (tensorPower n S) (n * r) := by
  simpa [integral_identity_labelled_tensors] using ExpPolynomialCondition.integral_in_proof hG0Impl (X := fun _ : Fin n => X) fun _ => h

theorem padic_val_rat_le_r (h : ExpPolynomialCondition F ℓ G y S r) {x : ∀ v, X v} (hx : S x ≠ 0) : -(padicValRat ℓ (S x) : ℝ) ≤ r := by
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  obtain ⟨j, hj⟩ := padic_val_rat_bound hm hx
  have h1 := (single_le_sum (f := fun j => Real.exp ((F.val (labelledTensor (t j) y) - m j) / G))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hw
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hG0Impl] at h1
  have h2 : (m j : ℝ) ≤ padicValRat ℓ ((∑ j, t j) x) := by exact_mod_cast hj
  linarith [F.value_nonneg_labelled_tensor (labelledTensor (t j) y)]

end ExpPolynomialCondition

section dimInProof
variable (hG0Impl : 0 < G)
include hG0Impl

private theorem log_exp_protected_padic_val_rat {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ} (hm : ∀ j, PadicNormCondition ℓ (m j) (t j))
    (h0 : ∑ j, t j ≠ 0) :
    ExpPolynomialCondition F ℓ G y (∑ j, t j) (G * Real.log (∑ j, Real.exp ((F.val (labelledTensor (t j) y) - m j) / G))) := by
  obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h0
  refine ⟨J, t, m, hm, rfl, le_of_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hG0Impl.ne', Real.exp_log (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, hj⟩)]

theorem ExpPolynomialCondition.r_bound_protected_padic_val_rat (h : ExpPolynomialCondition F ℓ G y S r) (h0 : S ≠ 0) : sInfLog F ℓ G S y ≤ r := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  set s : Finset (Fin J) := {j | t j ≠ 0} with hs
  let e : Fin s.card → Fin J := s.orderEmbOfFin rfl
  have hsum {M : Type} [AddCommMonoid M] (f : Fin J → M) : ∑ j, f (e j) = ∑ j ∈ s, f j := by
    rw [← sum_coe_sort s, ← (s.orderIsoOfFin rfl).toEquiv.sum_comp]
    rfl
  refine csInf_le_of_le ⟨-(padicValRat ℓ ((∑ j, t j) x) : ℝ), ?_⟩
    ⟨_, fun j => t (e j), fun j => m (e j), fun j => ⟨?_, hm _⟩, ?_, rfl⟩ ?_
  · rintro _ ⟨J', t', m', hm', ht', rfl⟩
    rw [ht'] at hx h0 ⊢
    exact (log_exp_protected_padic_val_rat hG0Impl (fun j => (hm' j).2) h0).padic_val_rat_le_r hG0Impl hx
  · exact (mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
  · rw [hsum, sum_filter_ne_zero]
  · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h0
    rw [hsum fun j => Real.exp ((F.val (labelledTensor (t j) y) - m j) / G), ← le_div_iff₀' hG0Impl,
      Real.log_le_iff_le_exp (sum_pos (fun _ _ => Real.exp_pos _) ⟨j, by simpa [hs] using hj⟩)]
    exact (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hw

theorem exists_lt_of_cs_inf_lt_log_exp (h0 : S ≠ 0) (h : sInfLog F ℓ G S y < r) : ExpPolynomialCondition F ℓ G y S r := by
  obtain ⟨m₀, hm₀⟩ := exists_exists_ge_padic_val_rat (ℓ := ℓ) S
  obtain ⟨_, ⟨J, t, m, hm, rfl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (by exact ⟨_, 1, fun _ => S, fun _ => m₀, fun _ => ⟨h0, hm₀⟩, by simp, rfl⟩) h
  exact (log_exp_protected_padic_val_rat hG0Impl (fun j => (hm j).2) h0).mono hG0Impl hlt.le

end dimInProof
end ArithmeticProofFramework.FlatRealization
