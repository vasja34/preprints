-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

private def aevalEqRange (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem ioc_identity (s : ℝ) : aevalEqRange s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [aevalEqRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem ioc_identity_deg_identity_top_identity_gt (s a : ℝ) : |aevalEqRange s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [aevalEqRange, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem ioi_eq_log (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_in_proof_deg_identity_top_identity_gt (s : ℝ) : Integrable (aevalEqRange s) := by
  rw [ioc_identity]; exact (integrable_ioc _ _).sub (integrable_ioc _ _)

private theorem ioi_eq_pow (s : ℝ) : ∫ a, aevalEqRange s a = s := by
  rw [ioc_identity, integral_sub (integrable_ioc _ _) (integrable_ioc _ _), ioi_eq_log, ioi_eq_log, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_identity_deg_identity_top_identity_gt (s : ℝ) : ∫ a, |aevalEqRange s a| = |s| := by
  simp only [ioc_identity_deg_identity_top_identity_gt]
  rw [integral_add (integrable_ioc _ _) (integrable_ioc _ _), ioi_eq_log, ioi_eq_log, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_gt_prod (x y : L2Filtration L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => aevalEqRange q.1.1 q.2 * q.1.2) ((jointRankMeasure x y).prod volume) := by
  have measurableGtENNReal : Measurable fun q : (ℝ × ℝ) × ℝ => aevalEqRange q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measurableGtENNReal.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_in_proof_deg_identity_top_identity_gt p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_identity_deg_identity_top_identity_gt]
  simpa only [abs_mul] using (integrable_gt_measure_bounded_step_filtrations x y).abs

private theorem step_eq_integral (x y : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) = ∫ p, aevalEqRange p.1 a * p.2 ∂jointRankMeasure x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (jointRankMeasure x y) :=
    ((integrable_gt_measure_matrix_identity x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [matrix_eq_measure_matrix_identity, measure_identity_model x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_gt_measure_matrix_identity x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [aevalEqRange, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [aevalEqRange, h])

theorem integrable_gt_step_deg_identity_top_identity_gt (x y : L2Filtration L) :
    Integrable fun a => conePairing (ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0 := by
  simp only [step_eq_integral]
  exact (integrable_gt_prod x y).integral_prod_right

theorem integrable_eq_step (x y : L2Filtration L) : conePairing x y = ∫ a, (conePairing (ofLatticeElement (x.step a)) y - if a ≤ 0 then y.firstMoment else 0) := by
  simp only [step_eq_integral]
  rw [← integral_integral_swap (integrable_gt_prod x y), low_identity]
  simp only [integral_mul_const, ioi_eq_pow]

theorem integrable_gt_step (S : L) (x : L2Filtration L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [matrix_identity_of_lattice_element, matrix_identity_eq, inf_comm S] using integrable_gt_step_deg_identity_top_identity_gt x (ofLatticeElement S)

theorem step_identity_deg_identity_top_identity_gt (S : L) (x : L2Filtration L) :
    conePairing (ofLatticeElement S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [matrix_identity_of_lattice_element, matrix_identity_eq, inf_comm S, matrix_identity x] using integrable_eq_step x (ofLatticeElement S)

theorem dist_identity_deg_identity_top_identity_gt (S T : L) : dist (ofLatticeElement S) (ofLatticeElement T) ^ 2 = RealValuedLattice.rankDistance S T := by
  rw [integrable_on_eq_ioi, pow_identity_matrix_identity, pow_identity_matrix_identity, matrix_identity_of_lattice_element, RealValuedLattice.add_identity_a_eq_top]

theorem tendsto_gt_step (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.rankMeasure) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← rank_measure_ici_eq_val_step, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_gt_step_deg_identity_top_identity_gt (x : L2Filtration L) (a : ℝ) :
    Tendsto (fun b => ofLatticeElement (x.step b)) (𝓝[<] a) (𝓝 (ofLatticeElement (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_gt_step x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← RealValuedLattice.rank_distance_of_le (x.anti (le_of_lt hb)), RealValuedLattice.sup_comm_inf_comm_eq, ← dist_identity_deg_identity_top_identity_gt, Real.sqrt_sq dist_nonneg]

private theorem value_eq_zero_embeddings_and_limits {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! hNeInProof
  have := measure_mono_null (s := Ioo l a) (fun b hb => hNeInProof b hb) ae
  simp [hl.not_ge] at this

theorem matrix_identity_embeddings_and_limits {V y z : L2Filtration L} (h : conePairing V (y ⊞₂ z) = conePairing V y + conePairing V z) (a : ℝ) :
    conePairing (ofLatticeElement (V.step a)) (y ⊞₂ z) = conePairing (ofLatticeElement (V.step a)) y + conePairing (ofLatticeElement (V.step a)) z := by
  obtain ⟨matrixLst, complexMatrixBound⟩ : ∃ matrixLst : L2Filtration L → ℝ → ℝ,
      ∀ w b, matrixLst w b = conePairing (ofLatticeElement (V.step b)) w - if b ≤ 0 then w.firstMoment else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (matrixLst w) := fun w => funext (complexMatrixBound w) ▸ integrable_gt_step_deg_identity_top_identity_gt V w
  have eq : ∀ w, ∫ b, matrixLst w b = conePairing V w := fun w => by simp only [complexMatrixBound, ← integrable_eq_step]
  have split : ∀ b, matrixLst (y ⊞₂ z) b - (matrixLst y b + matrixLst z b) =
      conePairing (ofLatticeElement (V.step b)) (y ⊞₂ z) - (conePairing (ofLatticeElement (V.step b)) y + conePairing (ofLatticeElement (V.step b)) z) := fun b => by
    simp only [complexMatrixBound, add_identity]
    split_ifs <;> ring
  have revInProof : Integrable fun b => matrixLst y b + matrixLst z b := (int y).add (int z)
  have zero : ∫ b, (matrixLst (y ⊞₂ z) b - (matrixLst y b + matrixLst z b)) = 0 := by
    rw [integral_sub (int _) revInProof, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have hIntegrableEqInt : Integrable fun b => matrixLst (y ⊞₂ z) b - (matrixLst y b + matrixLst z b) := (int _).sub revInProof
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (matrix_bound _ y z)).trans_eq (split b).symm) hIntegrableEqInt).1 zero
  have cont : ∀ w : L2Filtration L, Tendsto (fun b => conePairing (ofLatticeElement (V.step b)) w) (𝓝[<] a) (𝓝 (conePairing (ofLatticeElement (V.step a)) w)) :=
    fun w => ((continuous_gt_matrix.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_gt_step_deg_identity_top_identity_gt V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (value_eq_zero_embeddings_and_limits ae ((cont _).sub ((cont y).add (cont z))))

end L2Filtration
end ArithmeticProofFramework
