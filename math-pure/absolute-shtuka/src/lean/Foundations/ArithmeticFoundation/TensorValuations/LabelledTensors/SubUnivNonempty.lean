-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelledTensors.RecGt

@[expose] public section

open Finset

namespace ArithmeticProofFramework.L2Point



variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P)

theorem a_le_b_sub_univ_nonempty {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def subSubUnivNonempty (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem univ_identity_sub_univ_nonempty (y : V → P) : subSubUnivNonempty F y univ = F.g y := by
  refine F.le_antisymm_log_eq (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def subLabelledTensors (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem sum_eq_single_ite_eq_left_gt {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : subLabelledTensors S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [subLabelledTensors, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem value_eq_zero_sub_univ_nonempty {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (hvImpl : v ∈ S) (h : (z u).2 ≠ (z v).2) : subLabelledTensors S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v hvImpl).symm)

theorem polynomial_bound_nonempty (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (labelledTensor (subLabelledTensors (insert q S) T) y) ≤
      F.val (labelledTensor (subLabelledTensors S T) y) + (subSubUnivNonempty F y (insert q S) - subSubUnivNonempty F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, subLabelledTensors S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v hvImpl => by_contra fun h => hz (value_eq_zero_sub_univ_nonempty T hu hvImpl h)
  refine le_trans (F.finrank_bound (IsRationalTensorRestriction.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.polynomial_bound (subLabelledTensors S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, sum_eq_single_ite_eq_left_gt hS T h, sum_eq_single_ite_eq_left_gt (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, hNeInProof⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact value_eq_zero_sub_univ_nonempty T (mem_insert_of_mem hu) (mem_insert_self q S) hNeInProof

theorem polynomial_bound_sub_univ_nonempty (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (labelledTensor (subLabelledTensors (B ∪ S) T) y) ≤
      F.val (labelledTensor (subLabelledTensors S T) y) + (subSubUnivNonempty F y (B ∪ S) - subSubUnivNonempty F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := polynomial_bound_nonempty F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem equiv_perm_sub_univ_nonempty [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction (tensorKroneckerProduct (equalityTensor (A := Equiv.Perm M) univ) (integralInProof (X := fun _ : M => X) T))
      (integralInProof (X := fun (_ : M) v => X v × M) fun _ => subLabelledTensors univ T) := by
  refine IsRationalTensorRestriction.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [tensorKroneckerProduct, integralInProof, equalityTensor]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [sum_eq_single_ite_eq_left_gt univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, hNeInProof⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (value_eq_zero_sub_univ_nonempty T (mem_univ u) (mem_univ v) hNeInProof)).symm

theorem log_bound_sub_univ_nonempty (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem log_le_polynomial_labelled_tensors [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (labelledTensor (subLabelledTensors univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : subLabelledTensors univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (IsRationalTensorRestriction.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (sum_eq_single_ite_eq_left_gt univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).lam_ne_zero (hT m)
  have h1 := F.finrank_bound (equiv_perm_sub_univ_nonempty T) y
  rw [F.mul _ _ y (ne_iff_arbitrary _) (integral_ne_zero hT), F.mv_polynomial_identity, F.integral_in_proof _ hT, F.integral_in_proof _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (labelledTensor (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (labelledTensor (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (log_bound_sub_univ_nonempty (Fintype.card M)) (F.value_nonneg_label_space_geometry y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem integral_gt [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    IsRationalTensorRestriction (subLabelledTensors univ fun w : Fin n → M => integralInProof (X := fun _ : Fin n => X) fun i => T (w i))
      (tensorPower n (subLabelledTensors univ T)) := by
  refine IsRationalTensorRestriction.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [sum_eq_single_ite_eq_left_gt univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (sum_eq_single_ite_eq_left_gt univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [value_eq_zero_sub_univ_nonempty _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (value_eq_zero_sub_univ_nonempty T (mem_univ u) (mem_univ o) hi)).symm

theorem log_le_polynomial_nonempty [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (labelledTensor (subLabelledTensors univ T) y) := by
  refine a_le_b_sub_univ_nonempty (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := log_le_polynomial_labelled_tensors F (fun w : Fin n → M => integralInProof (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨integral_ne_zero fun i => hT (w i), by
      rw [F.integral_in_proof _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (labelledTensor (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.finrank_bound (integral_gt T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem log_le_polynomial_sub_univ_nonempty [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + subSubUnivNonempty F y S * Real.log (Fintype.card M) ≤ F.val (labelledTensor (subLabelledTensors S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := log_le_polynomial_nonempty F T y h
  have h2 := polynomial_bound_sub_univ_nonempty F T y hS univ
  rw [union_eq_left.2 (subset_univ S), univ_identity_sub_univ_nonempty] at h2
  linarith

end ArithmeticProofFramework.L2Point
