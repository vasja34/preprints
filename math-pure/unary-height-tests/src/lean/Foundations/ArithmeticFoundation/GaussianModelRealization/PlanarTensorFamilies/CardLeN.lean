-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.EvalIffBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem matrix_bound_card_le_n (b : R) (a : μ ⊕ ι → C) :
    r.matrixConvexHullPerimeters (fun _ : Unit => b) a ≤ r.matrixConvexHullPerimeters (fun _ : Unit => b) (a ∘ .inl) + r.matrixConvexHullPerimeters (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem matrix_bound_planar_tensor_families (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.matrixConvexHullPerimeters (fun _ : Unit => b) a + ∑ m, r.ackMembership b (a (e m)) ≤
      r.matrixConvexHullPerimeters (fun _ : Unit => b) (a ∘ e) + ∑ i, r.ackMembership b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.matrixConvexHullPerimeters (fun _ : Unit => b) (a ∘ E) = r.matrixConvexHullPerimeters (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.reindex_impl (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := matrix_bound_card_le_n r b (a ∘ E)
  have h3 := r.ack_membership_bound (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.ackMembership b (a i) = ∑ m, r.ackMembership b (a (e m)) + ∑ i, r.ackMembership b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold PreorderMatrixColTagData.matrixConvexHullPerimeters at h2 ⊢
  linarith
end rank

theorem ack_membership_eq_exp_card_le_n {C R : Type} {r : CardMonoCondition C R} (hr : r.LocSubmoduleConditionScalarSubmoduleMaps) (b : Tag R) (c : C) (h : ℝ) :
    r.ackMembership b ⟨c, h⟩ = Real.exp h * r.ackMembership b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, PreorderMatrixColTagData.ackMembership] using key

def adjoinIdentityProductSubmodules {A : Type} [Fintype A] (l : ℝ) (c : MvPolynomialMatrix A) (n : ℕ) : KroneckerMapTraceEnd :=
  adjoinIdentity l (fun _ : Unit => MvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => MvPolynomialMatrix.sub_polynomial_matrix_congruence A)
    (fun i : Fin (n + 1) => MvPolynomialMatrix.productSubmodules fun p => if p = i then MvPolynomialMatrix.sub_polynomial_matrix_congruence A else c) fun _ _ => 1

def adjoinIdentityCardLeN {A : Type} [Fintype A] (l : ℝ) (c : MvPolynomialMatrix A) (β : ℝ) : KroneckerMapTraceEnd :=
  adjoinIdentity l (fun _ : Unit => MvPolynomialMatrix.sub_polynomial_matrix_congruence A) (fun o : Bool => if o then c.up β else MvPolynomialMatrix.sub_polynomial_matrix_congruence A) fun _ _ => 1

def cardLeN {A P : Type} [Fintype A] [Fintype P] (c : MvPolynomialMatrix A) (f : P → Bool) : MvPolynomialMatrix (P → A) :=
  MvPolynomialMatrix.productSubmodules fun p => if f p then c else MvPolynomialMatrix.sub_polynomial_matrix_congruence A

theorem sum_eq_product_submodules {A P : Type} [Fintype A] [Fintype P] (c : MvPolynomialMatrix A) (f : P → Bool) (l β : ℝ) :
    (cardLeN c f).up (l * ∑ p, if f p then β else 0) =
      MvPolynomialMatrix.productSubmodules fun p => if f p then c.up (l * β) else MvPolynomialMatrix.sub_polynomial_matrix_congruence A := by
  rw [cardLeN, mul_sum, ← product_submodules_identity]
  congr 1
  funext p
  cases f p <;> simp [one_point_identity_ack_membership_identity]

theorem ideal_membership_le_card {A P : Type} [Fintype A] [Fintype P] (c : MvPolynomialMatrix A) (f : P → Bool) :
    (cardLeN c f).idealMembership ≤ Fintype.card P * c.idealMembership := by
  refine (MvPolynomialMatrix.product_submodules_le_sum _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [ideal_membership_eq_zero] using c.value_nonneg_planar_tensor_families
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, MvPolynomialMatrix (𝒜 σ)}

theorem tendsto_gt_product_submodules {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (evalEqZero l (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (evalEqZero l (MvPolynomialMatrix.productSubmodules fun _ : ι => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 σ)) (cardLeN (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [cardLeN, product_submodules_eq_prod]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (one_identity_comap_submodule F hl.le l).symm)
  · exact hP

theorem tendsto_le_exp (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).idealMembership) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (evalEqZero l (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (adjoinIdentityCardLeN l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (adjoinIdentityProductSubmodules l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have infCardLeN := tendsto_gt_product_submodules F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := exists_data_at_to_nn_real F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => cardLeN (c σ) f)
    (fun (_ : Unit) σ => MvPolynomialMatrix.productSubmodules fun _ : Fin (n + 1) => MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 σ))
    (fun f => squeeze_zero (fun _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _) (fun σ => ideal_membership_le_card _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => MvPolynomialMatrix.value_nonneg_planar_tensor_families _) (fun σ => MvPolynomialMatrix.product_submodules_le_sum _) (by simp [ideal_membership_eq_zero]))
    fun f _ => ⟨_, (infCardLeN f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have honeImpl (f) : r.ackMembership ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [ack_membership_eq_exp_card_le_n hshift, tendsto_nhds_unique (hr.ack_membership F f ()) (infCardLeN f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have hallImpl : ∑ f, r.ackMembership ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [honeImpl]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.ackMembership ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.ackMembership ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [honeImpl, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have hbig : T ^ (n + 1) ≤ r.matrixConvexHullPerimeters (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := product_submodules_gt F (P := Fin (n + 1)) l hl (MvPolynomialMatrix.sub_polynomial_matrix_congruence (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else MvPolynomialMatrix.sub_polynomial_matrix_congruence _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, one_point_identity_ack_membership_identity, a, sum_eq_product_submodules, adjoinIdentityCardLeN] using h
  refine ⟨r.matrixConvexHullPerimeters (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [one_point_identity_ack_membership_identity, adjoinIdentityProductSubmodules, cardLeN, e]
  · have hupImpl : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := matrix_bound_planar_tensor_families r ⟨(), 0⟩ a he
    rw [hallImpl, hsome, hupImpl] at split
    rw [Real.exp_nat_mul] at hcol
    unfold PreorderMatrixColTagData.matrixConvexHullPerimeters at split hbig ⊢
    linarith

theorem pow_le_n {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have hAevalGtElim : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hAevalGtElim).2 hn
  have hCastRingHomEqMvPolynomial : u * Q = n + 1 := div_mul_cancel₀ _ hAevalGtElim.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) hAevalGtElim.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← hCastRingHomEqMvPolynomial]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have hpowImpl : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
