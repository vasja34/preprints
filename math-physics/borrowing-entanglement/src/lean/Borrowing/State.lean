module

public import Borrowing.Lists
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Bipartite pure states in Schmidt coordinates. -/
noncomputable section
namespace Borrowing
open Finset
open scoped ComplexConjugate InnerProductSpace TensorProduct

variable {ι E F : Type*} [LinearOrder ι] [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A Schmidt expansion on the entire bipartite space. -/
def schmidt (a : ι → ℝ) (u : ι → E) (v : ι → F) : E ⊗[ℂ] F :=
  ∑ i, (a i : ℂ) • (u i ⊗ₜ[ℂ] v i)

theorem inner_scaled {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (x y : H) (c d : ℝ) :
      ⟪(c : ℂ) • x, (d : ℂ) • y⟫_ℂ = (c : ℂ) * d * ⟪x,y⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, mul_assoc]

omit [LinearOrder ι] in
theorem inner_schmidt (a b : ι → ℝ) (u x : ι → E) (v y : ι → F) :
    ⟪schmidt a u v, schmidt b x y⟫_ℂ =
    ∑ i, ∑ j, (a i : ℂ) * (b j : ℂ) * (⟪u i, x j⟫_ℂ * ⟪v i, y j⟫_ℂ) := by
  unfold schmidt
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  exact (inner_scaled (u i ⊗ₜ[ℂ] v i) (x j ⊗ₜ[ℂ] y j) (a i) (b j)).trans
    (congrArg ((a i : ℂ) * (b j : ℂ) * ·) (TensorProduct.inner_tmul ℂ _ _ _ _))

theorem inner_aligned (a b : ι → ℝ) {u : ι → E} {v : ι → F}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ⟪schmidt a u v, schmidt b u v⟫_ℂ = ((∑ i, a i * b i : ℝ) : ℂ) := by
  rw [inner_schmidt, Complex.ofReal_sum]
  simp [orthonormal_iff_ite.mp hu, orthonormal_iff_ite.mp hv,
    mul_ite]

theorem schmidt_unit {a : ι → ℝ} {u : ι → E} {v : ι → F}
    (ha : ∑ i, a i^2 = 1) (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ‖schmidt a u v‖^2 = 1 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_aligned _ _ hu hv]
  simp only [← sq, ha, Complex.ofReal_one]
  exact Complex.one_re

def capacity (u x : ι → E) (v y : ι → F) (i j : ι) : ℝ :=
  (‖⟪u i, x j⟫_ℂ‖^2 + ‖⟪v i, y j⟫_ℂ‖^2)/2

omit [LinearOrder ι] in
/-- Both capacity bounds are Bessel inequalities, also for larger output spaces. -/
theorem capacity_admissible {u x : ι → E} {v y : ι → F}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    Admissible (capacity u x v y) := by
  refine ⟨fun i j => by unfold capacity; positivity, ?_, ?_⟩
  · intro i
    have a := hx.sum_inner_products_le (u i) (s := univ)
    have b := hy.sum_inner_products_le (v i) (s := univ)
    rw [hu.norm_eq_one i] at a
    rw [hv.norm_eq_one i] at b
    simp only [capacity, ← sum_div, sum_add_distrib, norm_inner_symm (u i), norm_inner_symm (v i)]
    linarith
  · intro j
    have a := hu.sum_inner_products_le (x j) (s := univ)
    have b := hv.sum_inner_products_le (y j) (s := univ)
    rw [hx.norm_eq_one j] at a
    rw [hy.norm_eq_one j] at b
    simp only [capacity, ← sum_div, sum_add_distrib]
    linarith

/-- The complex tensor overlap is controlled by the ordered list overlap. -/
theorem schmidt_bound {a b : ι → ℝ} {u x : ι → E} {v y : ι → F}
    (ha : Antitone a) (hb : Antitone b) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ‖⟪schmidt a u v, schmidt b x y⟫_ℂ‖ ≤ ∑ i, a i * b i := by
  rw [inner_schmidt]
  refine le_trans ?_ (ordered_matching ha hb ha0 hb0 (capacity_admissible hu hv hx hy))
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 _),
    abs_of_nonneg (hb0 _), capacity]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha0 i) (hb0 j))
  nlinarith only [sq_nonneg (‖⟪u i, x j⟫_ℂ‖ - ‖⟪v i, y j⟫_ℂ‖)]

omit [LinearOrder ι] in
/-- Every orthonormal output frame is attainable by a local linear isometry. -/
theorem realize_frame (b : OrthonormalBasis ι ℂ E) {u : ι → F}
    (hu : Orthonormal ℂ u) :
    ∃ U : E →ₗᵢ[ℂ] F, U ∘ b = u := by
  let f : E →ₗ[ℂ] F := b.toBasis.constr ℂ u
  have h : f ∘ b.toBasis = u := funext fun i => b.toBasis.constr_basis ℂ u i
  have hb : Orthonormal ℂ b.toBasis := by rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  refine ⟨f.isometryOfOrthonormal hb (h.symm ▸ hu), ?_⟩
  rw [LinearMap.coe_isometryOfOrthonormal, ← OrthonormalBasis.coe_toBasis]
  exact h

theorem sorted_frame {n : ℕ} (a : Fin n → ℝ) (u : Fin n → E) (v : Fin n → F) :
    schmidt (sorted a) (u ∘ Tuple.sortDesc a) (v ∘ Tuple.sortDesc a) = schmidt a u v :=
  Equiv.sum_comp (Tuple.sortDesc a) (fun i => (a i : ℂ) • (u i ⊗ₜ[ℂ] v i))

end Borrowing
