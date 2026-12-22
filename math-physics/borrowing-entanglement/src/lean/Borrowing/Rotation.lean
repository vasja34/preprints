module

public import Borrowing.Gaussian

@[expose] public section

/-! Rotate both axes together, keeping their Gaussian joint law. -/
noncomputable section
namespace Borrowing
open Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spin (a c : E) (u : ℝ) : E := cos u • a + sin u • c

theorem spin_gram {a c : E} (h : ⟪a,c⟫ = 0) (he : ⟪c,c⟫ = ⟪a,a⟫) (u v : ℝ) :
    ⟪spin a c u,spin a c v⟫ = cos (u-v)*⟪a,a⟫ := by
  simp only [spin,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a c,h,he,cos_sub]
  ring

theorem spin_self {a c : E} (h : ⟪a,c⟫ = 0) (he : ⟪c,c⟫ = ⟪a,a⟫) (u : ℝ) :
    ⟪spin a c u,spin a c u⟫ = ⟪a,a⟫ := by
  rw [spin_gram h he,sub_self,cos_zero,one_mul]

theorem spin_representation {a b : E} {θ : ℝ} (ht : 0 < sin θ)
    (h : ⟪a,b⟫ = cos θ * ⟪a,a⟫) (he : ⟪b,b⟫ = ⟪a,a⟫) :
    ∃ c : E, ⟪a,c⟫ = 0 ∧ ⟪c,c⟫ = ⟪a,a⟫ ∧ b = spin a c θ := by
  refine ⟨(sin θ)⁻¹ • (b - cos θ • a),?_,?_,?_⟩
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,h,sub_self,mul_zero]
  · simp only [real_inner_smul_right,real_inner_smul_left,inner_sub_left,inner_sub_right,
      real_inner_comm a b,he,h]
    field_simp
    linarith only [congrArg (fun t : ℝ => t*⟪a,a⟫) (sin_sq_add_cos_sq θ)]
  · rw [spin,smul_inv_smul₀ ht.ne',add_sub_cancel]

theorem projection_spin (a c z : E) (u : ℝ) :
    ⟪z,spin a c u⟫ = oscillation ⟪z,a⟫ ⟪z,c⟫ u := by
  rw [spin,inner_add_right,real_inner_smul_right,real_inner_smul_right,oscillation]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem rotated_exit {a c : E} (h : ⟪a,c⟫ = 0) (he : ⟪c,c⟫ = ⟪a,a⟫) (t u θ : ℝ) :
    exitMass (spin a c u) (spin a c (u+θ)) t = exitMass a (spin a c θ) t := by
  have h0 : spin a c 0 = a := by simp [spin]
  have hg : joint (spin a c u) (spin a c (u+θ)) = joint (spin a c 0) (spin a c θ) := by
    apply gram_law
    · rw [spin_self h he,spin_self h he]
    · rw [spin_self h he,spin_self h he]
    · rw [spin_gram h he,spin_gram h he,show u-(u+θ)=0-θ by ring]
  rw [h0] at hg
  rw [exitMass,exitMass,hg]

end Borrowing
