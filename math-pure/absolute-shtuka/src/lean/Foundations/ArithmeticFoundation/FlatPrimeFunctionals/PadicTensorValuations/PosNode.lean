-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.CongruenceCondition
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section posNodeShift
variable {P : Type}

def posNodeShift (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (labelledTensor T y) - rankClosure F ℓ G T y

variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0Impl : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hG0Impl

theorem pos_node_identity (h : ProtectedCondition S T) (hT : T ≠ 0) : posNodeShift F ℓ G S y = posNodeShift F ℓ G T y := by
  rw [posNodeShift, posNodeShift, F.congr h,
    le_antisymm (imp_mono_subset hℓ hG hG0Impl h.1 (s_ne_zero h hT)) (imp_mono_subset hℓ hG hG0Impl h.2 hT)]

theorem pos_node_bound_pos_node (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    posNodeShift F ℓ G S y ≤ posNodeShift F ℓ G (tensorKroneckerProduct S T) y := by
  rw [posNodeShift, posNodeShift, F.mul _ _ y hS hT]
  linarith [add_bound_infimum_product_identity hℓ hG hG0Impl hS hT, m_bound_sum_le_log hℓ hG hG0Impl hint hT]

theorem pos_node_bound {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → SInfData V} {w : SInfData V}
    (hw : ProtectedCondition w.evalEqSum (integralInProof fun i => (z i).evalEqSum)) (hS : S ≠ 0) (i : ι) :
    posNodeShift F ℓ G (tensorKroneckerProduct S (z i).evalEqSum) y ≤ posNodeShift F ℓ G (tensorKroneckerProduct S w.evalEqSum) y := by
  let r := integralInProof fun k : {k // k ≠ i} => (z k).evalEqSum
  have hr : r ≠ 0 := integral_ne_zero fun k => (z k).value_ne_zero_s_inf_integral
  have hsplit : ProtectedCondition (integralInProof fun i => (z i).evalEqSum) (tensorKroneckerProduct (z i).evalEqSum r) :=
    ProtectedCondition.of_isomorphic (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : ProtectedCondition (tensorKroneckerProduct (tensorKroneckerProduct S (z i).evalEqSum) r) (tensorKroneckerProduct S w.evalEqSum) := protected_condition (of_isomorphic_equiv_finrank_bound ..)
    (protected_condition_congruence_condition ⟨MaxCondition.refl_impl S, MaxCondition.refl_impl S⟩ (protected_condition_padic_tensor_valuations (protected_condition hw hsplit)))
  rw [← pos_node_identity hℓ hG hG0Impl he (value_ne_zero_of_isomorphic hS w.value_ne_zero_s_inf_integral)]
  exact pos_node_bound_pos_node hℓ hG hG0Impl (value_ne_zero_of_isomorphic hS (z i).value_ne_zero_s_inf_integral) hr (Integral.integral_in_proof fun k => (z k).valuation_le_mul)

end posNodeShift

theorem polynomial_identity_pos_node (F G : Flat) (z : SInfData V) (y : V → EuclideanPlane) : F.val (labelledTensor z.evalEqSum y) = G.val (labelledTensor z.evalEqSum y) := by
  rw [SInfData.evalEqSum, F.integral_in_proof _ fun _ => ne_iff_arbitrary _, G.integral_in_proof _ fun _ => ne_iff_arbitrary _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.log_card_label_space_geometry, G.log_card_label_space_geometry]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [TensorValuation.g, TensorValuation.g, F.const _ _ fun u => hS.elim u, G.const _ _ fun u => hS.elim u]
  · rw [F.vleft_identity, G.vleft_identity]

private theorem a_le_b_pos_node {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem a_le_b_step_const {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem log_pos_pos_node {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {EvalElimCondition Wo : V → Type} [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] {O : (∀ v, EvalElimCondition v × Wo v) → ℚ}
  {y : V → EuclideanPlane} {ord : V → ℕ} {specCommRingCatVleftIdentityLeRfl h j c G : ℝ}

private def equivArrowProdEquivProdArrowPosNode (n : ℕ) (v : V) : (Fin n → EvalElimCondition v) × (Fin n → Wo v) ≃ (Fin n → EvalElimCondition v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] in
private theorem ord_identity_pos_node (n : ℕ) (x) : ordInProof n O x = tensorPower n O fun v => equivArrowProdEquivProdArrowPosNode n v (x v) := rfl

private theorem polynomial_identity_padic_tensor_valuations (F : TensorValuation EuclideanPlane) (n : ℕ) : F.val (labelledTensor (ordInProof n O) y) = n * F.val (labelledTensor O y) := by
  rw [F.congr (ProtectedCondition.of_isomorphic _ (ord_identity_pos_node n)), F.pow]

private theorem ord_polynomial {F : TensorValuation EuclideanPlane} (h0 : O ≠ 0) (hValueNonnegVleftIdentityLeRfl : 0 < specCommRingCatVleftIdentityLeRfl) (intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData O y (F.val (labelledTensor O y) - specCommRingCatVleftIdentityLeRfl) c)
    {n : ℕ} (hn : 1 ≤ n) : SecNilIsNilpotentSecData (ordInProof n O) y (F.val (labelledTensor (ordInProof n O) y) - specCommRingCatVleftIdentityLeRfl) (n * c) := by
  intro G hG
  refine injective_surjective _ (ord_identity_pos_node n) ((intermediateFieldAdjoinVleftIdentityLeRfl G ?_).finrank_eq_submodule h0 n)
  rw [polynomial_identity_padic_tensor_valuations, polynomial_identity_padic_tensor_valuations] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem mul_identity_pos_node (n : ℕ) : logCardCongruenceCondition (fun v => Fin n → Wo v) = n * logCardCongruenceCondition Wo := by
  simp [logCardCongruenceCondition, mul_sum]

variable (C : LiouvilleFlatCertificate) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : OrdUpdateCondition O ord h) (hValueNonnegVleftIdentityLeRfl : 0 < specCommRingCatVleftIdentityLeRfl)
  (hj : 0 ≤ j) (intermediateFieldAdjoinVleftIdentityLeRfl : SecNilIsNilpotentSecData O y (C.F.val (labelledTensor O y) - specCommRingCatVleftIdentityLeRfl) (logCardCongruenceCondition Wo - j)) (hG : Flat.vleft y ≤ G) (hG0Impl : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hValueNonnegVleftIdentityLeRfl hj intermediateFieldAdjoinVleftIdentityLeRfl hG hG0Impl hS

private theorem log_bound_pos_node {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.vleft y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (posNodeShift C.F.toTensorValuation ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.vleft_identity y).trans_le hG
  have hallImpl := (eventually_all_finset S).2 fun ℓ hℓ => FlatRealization.polynomial_bound_labelled_tensors (hS ℓ hℓ) hg hG0Impl hO h0 hκ.1
  filter_upwards [hallImpl, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU hcongrImpl hb hvalImpl using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hlowImpl, hupImpl⟩ := log_pos_pos_node (mul_nonneg n.cast_nonneg hj)
  have he := ProtectedCondition.of_isomorphic _ (ord_identity_pos_node (O := O) n)
  have core := log_bound_padic_tensor_valuations C (he.1.valuation_le_mul (hO.finrank_eq_submodule n)) (s_ne_zero he (value_ne_zero_node_gt_add h0 n)) y (hh.ord_in_proof n) hValueNonnegVleftIdentityLeRfl
    (ord_polynomial h0 hValueNonnegVleftIdentityLeRfl intermediateFieldAdjoinVleftIdentityLeRfl hn1) hR ((mul_identity_pos_node n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => equivArrowProdEquivProdArrowPosNode n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => hcongrImpl ℓ hℓ _, fun hNeInProof => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (posNodeShift C.F.toTensorValuation ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : ProtectedCondition (fun x => U ℓ fun v => equivArrowProdEquivProdArrowPosNode n v (x v)) (U ℓ) := ProtectedCondition.of_isomorphic _ fun _ => rfl
    rw [C.F.congr hU', polynomial_identity_padic_tensor_valuations]
    exact hvalImpl ℓ hℓ (hU'.1.finrank_bound.lam_ne_zero hNeInProof)

private theorem log_le_add_pos_node : ∑ ℓ ∈ S, Real.log ℓ * posNodeShift C.F.toTensorValuation ℓ G O y ≤ h + j := by
  refine a_le_b_step_const (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.vleft y * Real.log 4 + 1) / κ
  have hη : Flat.vleft y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine a_le_b_pos_node (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((log_bound_pos_node C hO h0 hh hValueNonnegVleftIdentityLeRfl hj intermediateFieldAdjoinVleftIdentityLeRfl hG hG0Impl hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (posNodeShift C.F.toTensorValuation ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * posNodeShift C.F.toTensorValuation ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem OrdLogCardCondition.log_le_add_pos_node (C : LiouvilleFlatCertificate) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → EuclideanPlane} {ord : V → ℕ} {specCommRingCatVleftIdentityLeRfl h j G : ℝ} (hValueNonnegVleftIdentityLeRfl : 0 < specCommRingCatVleftIdentityLeRfl) (hj : 0 ≤ j) (hG : Flat.vleft y ≤ G)
    (hG0Impl : 0 < G) (aMemB : OrdLogCardCondition T y ord h j {F | C.F.val (labelledTensor T y) - specCommRingCatVleftIdentityLeRfl ≤ F.val (labelledTensor T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * posNodeShift C.F.toTensorValuation ℓ G T y ≤ h + j := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, he, hh, intermediateFieldAdjoinVleftIdentityLeRfl⟩ := aMemB
  have hPolynomialIdentityPosNode : SecNilIsNilpotentSecData O y (C.F.val (labelledTensor O y) - specCommRingCatVleftIdentityLeRfl) (logCardCongruenceCondition Wo - j) := fun F hF =>
    intermediateFieldAdjoinVleftIdentityLeRfl F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (OrdOrientedTheory.log_le_add_pos_node C (he.1.valuation_le_mul hT) (s_ne_zero he h0) hh hValueNonnegVleftIdentityLeRfl hj hPolynomialIdentityPosNode hG hG0Impl hS)
  rw [pos_node_identity (hS ℓ hℓ) ((C.F.vleft_identity y).trans_le hG) hG0Impl he h0]

end ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
