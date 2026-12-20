-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.EqvEvalIff
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SegmentSubsetConvexHullConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem value_nonneg_mul_le_log (Y : SamplePartition BinaryIndex) : 0 ≤ logUnivUniformDyadicSamples Y I j := Real.log_natCast_nonneg _

theorem log_univ_le_log (Y : SamplePartition BinaryIndex) : logUnivUniformDyadicSamples Y I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
  classical
  have h : #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (MatrixAckData I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logUnivUniformDyadicSamples]
  rcases Nat.eq_zero_or_pos #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem cast_succ_eq_succ {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def idealMemAdjoin {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : MvPolynomialMatrix (Fin (N i)) :=
  elimPos (Fin (N i)) (fun α => if α ≤ i then e α * derivMemW j else 0)
    (-(e i * derivMemW j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem c_m_field_properties_le_log (hx : TagCondition I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : UniformDyadicSample I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I))) ∧
      (cMFieldPropertiesUltrafilterRec I j x).ZXCondition ((MvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)).comapSubmodule f) ∧ (MvPolynomialMatrix.sub_polynomial_matrix_congruence _).ZXCondition ((MvPolynomialMatrix.productSubmodules (idealMemAdjoin 0 N j)).comapSubmodule f) := by
  obtain ⟨n, e, he, h0, hE⟩ := strict_mono_eq_univ fun e (he : e ∈ singleIdentityUltrafilterRec x) => e_pos_in_proof he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → SamplePartition BinaryIndex := Fin.snoc (fun α => x (e α)) ⊤
  have hLocGt : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have logIdealMemAdjoin : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have hY0Impl : Y 0 = ⊥ := (hLocGt 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact logIdealMemAdjoin ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [hLocGt, hLocGt]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := derivation_identity hj Y hY (hY0Impl ▸ bot_le) logIdealMemAdjoin
  have det : ∀ e', ImpCongrRightData ((MvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j)).comapSubmodule f) fun ω l => f ω l.1 := fun e' =>
    (ImpCongrRightData.product_submodules fun i => elim_pos_gt _ _ _).comap_submodule f
  have word : ∀ {e' ω ω'}, (∀ l, ((MvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j)).comapSubmodule f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : singleIdentityUltrafilterRec x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : singleIdentityUltrafilterRec x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((MvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)).comapSubmodule f).d ⟨i, some α⟩ = (cMFieldPropertiesUltrafilterRec I j x).d (some u) := fun u α i hα hi => by
    simp only [MvPolynomialMatrix.comapSubmodule, MvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos, cMFieldPropertiesUltrafilterRec, cMFieldPropertiesPlanarTensorFamilies, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, z_x_condition_polynomial_matrix_congruence (rec_gt_eqv_eval_iff _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    z_x_condition_polynomial_matrix_congruence (ImpCongrRightData.sub_polynomial_matrix_congruence _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, log_univ_le_log (I := I) (j := j) (Y i.castSucc), value_nonneg_mul_le_log (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.lab (x u) = ω'.lab (x u)
      rw [← hα, ← hLocGt]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -ioiLogUniv x I j = ∑ i, -(e i * derivMemW j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [succ_identity hx.1.1 e he h0 (hE.symm ▸ single_identity_eqv_eval_iff hx.1.1)]
    simp only [← hLocGt, Fintype.card_fin, hN]
    rw [← cast_succ_eq_succ e h0 (fun i => logUnivUniformDyadicSamples (Y i) I j) (by rw [logIdealMemAdjoin, log_univ_eq_zero]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [MvPolynomialMatrix.sub_polynomial_matrix_congruence, MvPolynomialMatrix.comapSubmodule, MvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos]

private theorem mul_mem_icc_ideal_mem_adjoin {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * derivMemW j else 0) ∈ Set.Icc 0 (e i * derivMemW j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (value_pos_tag_condition j).le, mul_le_mul_of_nonneg_right (he h) (value_pos_tag_condition j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (value_pos_tag_condition j).le⟩

private theorem product_submodules_le_exp (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (heImpl : Monotone e') (h0Impl : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (evalEqZero s (MvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)) (MvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (product_submodules_le_prod F hs.le hG (fun i => elim_pos_gt _ _ _) fun i => elim_pos_gt _ _ _).trans
    (prod_le_prod₀ (fun i _ => KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (elim_pos_le_exp F (mul_nonneg (h0 i) (value_pos_tag_condition j).le) (mul_nonneg (h0Impl i) (value_pos_tag_condition j).le)
    (mul_mem_icc_ideal_mem_adjoin he h0 j i) (mul_mem_icc_ideal_mem_adjoin heImpl h0Impl j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, pow_identity_tag_condition]
  field_simp
  ring

private theorem exists_exp_log (F : Flat) (hx : TagCondition I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (evalEqZero s (MvPolynomialMatrix.sub_polynomial_matrix_congruence _) (cMFieldPropertiesUltrafilterRec I j x)).ex F G ≤ B ∧ (evalEqZero s (cMFieldPropertiesUltrafilterRec I j x) (MvPolynomialMatrix.sub_polynomial_matrix_congruence _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := c_m_field_properties_le_log hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (MatrixAckData I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (UniformDyadicSample.nonempty_of_is_pushforward hj).map f
  constructor
  · refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule h₂ h₁) hG).trans ?_
    rw [comap_submodule_identity_segment_subset_convex_hull_convex_hull]
    simpa using product_submodules_le_exp F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (KroneckerMapTraceEnd.ZXCondition.sum_le_card F (matrix_in_proof_comap_submodule h₁ h₂) hG).trans ?_
    rw [comap_submodule_identity_segment_subset_convex_hull_convex_hull]
    simpa using product_submodules_le_exp F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem at_top_le_b (F : Flat) {x y : PartitionPath BinaryIndex} (hx : TagCondition I x) (hy : TagCondition I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cMFieldPropertiesUltrafilterRec I j y) (cMFieldPropertiesUltrafilterRec I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := exists_exp_log F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := exists_exp_log F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := KroneckerMapTraceEnd.ZXCondition.sum_le_card F (z_x_condition_shift (s / 2) (s / 2) (cMFieldPropertiesUltrafilterRec I j y) (cMFieldPropertiesUltrafilterRec I j x)) hs
  rw [add_halves, KroneckerMapTraceEnd.mul_identity_exp_mul_refl_trans_gen, shift_identity_planar_tensor_families] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _) ((KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen _ _ _).trans (hB j hj).1))

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
