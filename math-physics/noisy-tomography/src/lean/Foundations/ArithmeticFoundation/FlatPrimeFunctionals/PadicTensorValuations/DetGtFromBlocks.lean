-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.PolynomialLeCard
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.CondSuccCondition

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
variable {V : Type} {EvalElimCondition Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]

abbrev FlatCarrier (EvalElimCondition Wo : V → Type) (m ν : ℕ) : Type := (∀ s : LeadInlCarrier V m, Fin ν → EvalElimCondition s.1.2 × Wo s.1.2) → ℚ

abbrev flatDetGtFromBlocks (y : V → EuclideanPlane) (m : ℕ) (s : LeadInlCarrier V m) : EuclideanPlane := nodeNodeDiteEqRight y s.1

def FamConditionDetGtFromBlocks (T : (∀ v, EvalElimCondition v × Wo v) → ℚ) (m R ν : ℕ) (a : FlatCarrier EvalElimCondition Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((famNodeDiteEqRight T m R).finrankEqSubmodule ν).fderivEqMul u θ

variable {T : (∀ v, EvalElimCondition v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def detGtFromBlocks (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem mul_gt_det_gt_from_blocks {a : ι → FlatCarrier EvalElimCondition Wo m ν} (h : ∀ i, FamConditionDetGtFromBlocks T m R ν (a i)) (w : Fin n → ι) :
    FamConditionDetGtFromBlocks T m R (n * ν) fun x => flatCondSuccCondition a w fun s => detGtFromBlocks _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', hIcoMembership, h'⟩ := (famNodeDiteEqRight T m R).mul_eq_fin_prod_fin_equiv n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', hIcoMembership, funext fun x => ?_⟩
  rw [h', flatCondSuccCondition]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem FamConditionDetGtFromBlocks.eval_identity_tagged_functional_realization {a : FlatCarrier EvalElimCondition Wo m ν} (h : FamConditionDetGtFromBlocks T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : FlatCarrier EvalElimCondition Wo m (n * ν), FamConditionDetGtFromBlocks T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : LeadInlCarrier V m → EuclideanPlane), G.val (labelledTensor a' p) = n * G.val (labelledTensor a p) := by
  have e : ProtectedCondition (fun x => flatCondSuccCondition (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => detGtFromBlocks _ n ν (x s))
      (tensorPower n a) := ProtectedCondition.of_isomorphic (fun _ => detGtFromBlocks _ n ν) fun _ => rfl
  exact ⟨_, mul_gt_det_gt_from_blocks (fun _ => h) _, e.2.finrank_bound.lam_ne_zero (value_ne_zero_node_gt_add h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem space_ne_zero [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (intermediateFieldAdjoinVleftIdentityLeRfl : ∀ G ∈ K, PolynomialVleftCondition G T y c) (hs : ∀ G ∈ K, s < G.val (labelledTensor T y)) (m : ℕ) :
    ∃ (r measureOfNormedAddCommGroupContinuous : ℕ), 0 < measureOfNormedAddCommGroupContinuous ∧ ∀ ν, measureOfNormedAddCommGroupContinuous ∣ ν → ∃ a : Fin r → FlatCarrier EvalElimCondition Wo m ν, (∀ i, FamConditionDetGtFromBlocks T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (labelledTensor (a i) (flatDetGtFromBlocks y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : FlatCarrier EvalElimCondition Wo m ν, FamConditionDetGtFromBlocks T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (labelledTensor a (flatDetGtFromBlocks y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, hvImpl⟩ := fam_ne_card G h0 y (intermediateFieldAdjoinVleftIdentityLeRfl G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ hvImpl⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a hclImpl ha hvImpl using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (labelledTensor (a G) (flatDetGtFromBlocks y m))})
    (fun G => isOpen_lt continuous_const (Flat.continuous_gt_flat_hg _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, hvImpl _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : FlatCarrier EvalElimCondition Wo m ν', (FamConditionDetGtFromBlocks T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (labelledTensor (a G) (flatDetGtFromBlocks y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (labelledTensor a' (flatDetGtFromBlocks y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (hclImpl G).eval_identity_tagged_functional_realization (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem exp_card_det_gt_from_blocks {a : ι → FlatCarrier EvalElimCondition Wo m ν} (ha : ∀ i, FamConditionDetGtFromBlocks T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : OrdUpdateCondition T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(flatCondSuccCondition a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := mul_gt_det_gt_from_blocks ha w
  have := exp_bound_polynomial_le_card (u := u) hT hR hθ fun s => (detGtFromBlocks _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem exists_flat_vleft_det_gt_from_blocks (F : Flat) (y : V → EuclideanPlane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, EvalElimCondition v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (labelledTensor Y y) ≤ F.val (labelledTensor T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.vleft (flatDetGtFromBlocks y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → FlatCarrier EvalElimCondition Wo m ν), (∀ i, FamConditionDetGtFromBlocks T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, CondSuccCondition F (flatDetGtFromBlocks y m) (flatCondSuccCondition a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (labelledTensor T y) + Flat.vleft y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := polynomial_le_card_padic_tensor_valuations F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := mul_gt_det_gt_from_blocks ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : IsRationalTensorRestriction (fun z => A fun s => (detGtFromBlocks _ n ν).symm (z s)) A :=
    IsRationalTensorRestriction.sub' (fun _ => (detGtFromBlocks _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (detGtFromBlocks _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun hNeInProof => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (detGtFromBlocks _ n ν).symm (z s)
  · refine (F.finrank_bound res _).trans ((h4 (res.lam_ne_zero hNeInProof)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
