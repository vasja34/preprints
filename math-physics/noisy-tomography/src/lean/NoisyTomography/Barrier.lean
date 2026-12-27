import NoisyTomography.Problem

/-! Supporting planes and a two-matrix inequality for the log determinant. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {α : Type} [Fintype α] [DecidableEq α] {A C : Sq α}

theorem log_trace (ha : A.PosDef) : log A.det ≤ trace A - Fintype.card α := by
  rw [ha.1.det_eq_prod_eigenvalues,ha.1.trace_eq_sum_eigenvalues]
  change log (∏ i, ha.1.eigenvalues i) ≤ (∑ i, ha.1.eigenvalues i) - Fintype.card α
  rw [Real.log_prod (fun i _ => (ha.eigenvalues_pos i).ne')]
  simpa [Finset.sum_sub_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.log_le_sub_one_of_pos (ha.eigenvalues_pos i))

theorem product_support (ha : A.PosDef) (hc : C.PosDef) :
    log A.det + log C.det ≤ trace (A * C) - Fintype.card α := by
  obtain ⟨P,hp,e⟩ := gram_factor ha
  have hpt : IsUnit Pᵀ :=
    (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).mp hp)
  have h : (P * C * Pᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hc.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hpt)
  have b := log_trace h
  rw [trace_mul_cycle,det_mul,det_mul, mul_comm _ (det Pᵀ), ← mul_assoc, ← det_mul, ← e] at b
  rwa [← Real.log_mul ha.det_pos.ne' hc.det_pos.ne']

theorem supporting (ha : A.PosDef) (hc : C.PosDef) :
    log C.det - log A.det ≤ trace (A⁻¹ * (C-A)) := by
  have h := product_support ha.inv hc
  rw [det_nonsing_inv,Ring.inverse_eq_inv,Real.log_inv] at h
  rw [Matrix.mul_sub,trace_sub,nonsing_inv_mul A (det_unit ha),trace_one]
  linarith

theorem trace_pair_nonneg (ha : A.PosDef) (hc : C.PosSemidef) : 0 ≤ trace (A*C) := by
  obtain ⟨P,_,e⟩ := gram_factor ha
  have h := (hc.mul_mul_conjTranspose_same P).trace_nonneg
  rwa [conjTranspose_eq_transpose_of_trivial,trace_mul_cycle,← e] at h

set_option maxHeartbeats 1000000 in
omit [DecidableEq α] in
theorem pd_neighborhood (ha : A.PosDef) :
    ∀ᶠ D : Sq α in 𝓝 A, Dᵀ = D → D.PosDef := by
  let U : Set (Sq α × Vec α) := {w | 0 < w.2 ⬝ᵥ w.1 *ᵥ w.2}
  have hu : IsOpen U := by
    exact isOpen_lt continuous_const (show Continuous (fun w : Sq α × Vec α => w.2 ⬝ᵥ w.1 *ᵥ w.2) by fun_prop)
  have sub : ({A} : Set (Sq α)) ×ˢ Metric.sphere (0 : Vec α) 1 ⊆ U := by
    rintro ⟨D,x⟩ ⟨rfl : D = A,hx⟩
    have hn : x ≠ 0 := by intro h; simp [h] at hx
    simpa [U] using ha.dotProduct_mulVec_pos hn
  obtain ⟨u,v,hu',_,hs,ht,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Vec α) 1) hu sub
  filter_upwards [hu'.mem_nhds (hs (mem_singleton _))] with D hd hd'
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hd') ?_
  intro x hx
  have hs' : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec α) 1 := by
    simp only [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have b : 0 < (‖x‖⁻¹ • x) ⬝ᵥ D *ᵥ (‖x‖⁻¹ • x) :=
    h (a := (D, ‖x‖⁻¹ • x)) ⟨hd,ht hs'⟩
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at b
  simp only [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right b (by positivity)) (by positivity)

omit [DecidableEq α] in
theorem small_move (ha : A.PosDef) (hc : Cᵀ = C) :
    ∀ᶠ t : ℝ in 𝓝 0, (A + t • C).PosDef := by
  have b : Tendsto (fun t : ℝ => A + t • C) (𝓝 0) (𝓝 A) := by
    have b' : Continuous (fun t : ℝ => A + t • C) := by fun_prop
    simpa using b'.tendsto 0
  filter_upwards [b.eventually (pd_neighborhood ha)] with t ht
  exact ht (by rw [transpose_add,transpose_smul,hc,symmetric ha])

end NoisyTomography
