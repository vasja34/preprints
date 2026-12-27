import NoisyTomography.Boundary

/-! An exact spectral step, including the rejection of the nonpositive scalar root. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

def root (η b : ℝ) := (b + √(b^2+4*η))/2

theorem root_positive {η : ℝ} (h : 0 < η) (b : ℝ) :
    0 < root η b ∧ (b - √(b^2+4*η))/2 < 0 := by
  have p : |b| < √(b^2+4*η) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    linarith
  unfold root
  constructor <;> linarith [le_abs_self b,neg_le_abs b]

theorem root_equation {η : ℝ} (h : 0 < η) (b : ℝ) :
    root η b - η * (root η b)⁻¹ = b := by
  have hp := (root_positive h b).1.ne'
  field_simp
  unfold root
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ b^2 + 4*η)]

variable {α : Type} [Fintype α] [DecidableEq α] {A : Sq α}

def spectralStep (η : ℝ) (A : Sq α) : Sq α :=
  if h : A.IsHermitian then
    (Unitary.conjStarAlgAut ℝ (Sq α) h.eigenvectorUnitary)
      (Matrix.diagonal (fun i => root η (h.eigenvalues i)))
  else 1

theorem spectral_positive {η : ℝ} (h : 0 < η) (A : Sq α) : (spectralStep η A).PosDef := by
  unfold spectralStep
  split
  next ha =>
    let U : Sq α := ha.eigenvectorUnitary
    have he : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem ha.eigenvectorUnitary.2
    have hu : IsUnit Uᴴ := isUnit_of_mul_isUnit_right (by rw [he]; exact isUnit_one)
    have hp : (Matrix.diagonal (fun i => root η (ha.eigenvalues i))).PosDef :=
      PosDef.diagonal (fun i => (root_positive h _).1)
    rw [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose]
    simpa only [conjTranspose_conjTranspose,U] using
      hp.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hu)
  · exact PosDef.one

theorem spectral_equation {η : ℝ} (h : 0 < η) (ha : Aᵀ = A) :
    spectralStep η A - η • (spectralStep η A)⁻¹ = A := by
  have hh : A.IsHermitian := isHermitian_iff_isSymm.mpr ha
  let F := Unitary.conjStarAlgAut ℝ (Sq α) hh.eigenvectorUnitary
  let r := fun i => root η (hh.eigenvalues i)
  have inv : (F (Matrix.diagonal r))⁻¹ = F (Matrix.diagonal (fun i => (r i)⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul,diagonal_mul_diagonal]
    simp only [show ∀ i, r i * (r i)⁻¹ = 1 from
      fun i => mul_inv_cancel₀ (root_positive h (hh.eigenvalues i)).1.ne',diagonal_one,map_one]
  rw [spectralStep,dite_eq_left hh]
  change F (Matrix.diagonal r) - η • (F (Matrix.diagonal r))⁻¹ = A
  rw [inv,← map_smul,← map_sub,← diagonal_smul,diagonal_sub]
  have f : (fun i => r i - (η • (fun i => (r i)⁻¹)) i) = hh.eigenvalues :=
    funext fun i => root_equation h _
  rw [f]
  exact hh.spectral_theorem.symm

end NoisyTomography
