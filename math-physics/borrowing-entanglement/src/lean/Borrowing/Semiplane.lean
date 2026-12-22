module

public import Borrowing.Angle

@[expose] public section

/-! The one-sided angular bound is attained at a common threshold of zero. -/
noncomputable section
namespace Borrowing
open Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem null_projection {a : E} (ha : 0 < ⟪a,a⟫) :
    ∀ᵐ z ∂stdGaussian E, ⟪z,a⟫ ≠ 0 := by
  let L := innerSL ℝ a
  have hp : 0 < ‖L‖ ^ 2 := by
    rw [innerSL_apply_norm,← real_inner_self_eq_norm_sq]
    exact ha
  have hm : (stdGaussian E).map L = gaussianReal 0 ((‖L‖ ^ 2).toNNReal) := by
    rw [IsGaussian.map_eq_gaussianReal,variance_dual_stdGaussian,integral_strongDual_stdGaussian]
  have := nullSingletonClass_gaussianReal (μ:=0) (Real.toNNReal_pos.mpr hp).ne'
  have hz : (stdGaussian E).map L {0} = 0 := by rw [hm,measure_singleton]
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hz
  rw [ae_iff]
  convert hz using 2
  ext z
  simp [L,real_inner_comm a z]

theorem exit_opposite {a : E} (ha : 0 < ⟪a,a⟫) : exitMass a (-a) 0 = 1/2 := by
  have hj : joint a (-a) = joint (-a) a := by
    apply gram_law <;> simp
  have hs : exitMass a (-a) 0 = exitMass (-a) a 0 := by rw [exitMass,exitMass,hj]
  have h : (fun z => exitFlag 0 ⟪z,a⟫ ⟪z,-a⟫ + exitFlag 0 ⟪z,-a⟫ ⟪z,a⟫) =ᵐ[stdGaussian E]
      fun _ => (1:ℝ) := by
    filter_upwards [null_projection ha] with z hz
    simp only [inner_neg_right,exitFlag]
    rcases hz.lt_or_gt with ht | ht
    · simp [ht,ht.le,ht.not_ge]
    · simp [ht,ht.le]
  have hi := integral_congr_ae h
  rw [integral_add (integrable_exit _ _ _) (integrable_exit _ _ _),exit_integral,
    exit_integral,← hs] at hi
  simp only [integral_const,probReal_univ,one_smul] at hi
  linarith

theorem exit_triangle (a b c : E) (t : ℝ) :
    exitMass a c t ≤ exitMass a b t + exitMass b c t := by
  rw [← exit_integral,← exit_integral,← exit_integral,
    ← integral_add (integrable_exit _ _ _) (integrable_exit _ _ _)]
  apply integral_mono (integrable_exit _ _ _) ((integrable_exit _ _ _).add (integrable_exit _ _ _))
  intro z
  rcases le_or_gt t ⟪z,a⟫ with ha|ha <;> rcases le_or_gt t ⟪z,b⟫ with hb|hb <;>
    rcases le_or_gt t ⟪z,c⟫ with hc|hc <;>
    simp [exitFlag,ha,hb,hc,not_lt.mpr,not_le.mpr]

theorem zero_angle {a b : E} {ρ : ℝ} (ha : 0 < ⟪a,a⟫) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (h : ⟪a,b⟫ = ρ * ⟪a,a⟫) (he : ⟪b,b⟫ = ⟪a,a⟫) :
    exitMass a b 0 = arccos ρ/(2*π) := by
  refine le_antisymm (gaussian_angle hρ hρ' h he 0) ?_
  rcases hρ'.eq_or_lt with rfl|hlt
  · rw [arccos_one,zero_div]
    exact measureReal_nonneg
  set θ := arccos ρ
  have h0 : 0 < θ := arccos_pos.mpr hlt
  have h1 : θ < π := arccos_lt_pi.mpr (by linarith)
  obtain ⟨c,hc,hc',hc''⟩ := spin_representation
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h1) (sub_lt_self π h0)) (a:=b) (b:=-a)
    (by rw [inner_neg_right,real_inner_comm a b,h,cos_pi_sub,
      show cos θ = ρ from cos_arccos (by linarith) hρ',he,neg_mul])
    (by rw [inner_neg_left,inner_neg_right,neg_neg,he])
  have h2 := rotation_bound (sub_nonneg.mpr h1.le) hc hc' 0
  rw [← hc''] at h2
  have h3 := exit_triangle a b (-a) 0
  rw [exit_opposite ha] at h3
  have h4 : θ/(2*π)+(π-θ)/(2*π) = 1/2 := by have := pi_pos; field_simp; ring
  linarith only [h2,h3,h4]

end Borrowing
