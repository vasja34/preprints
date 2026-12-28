module

public import BrownianNeighbours.Heat
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

@[expose] public section
noncomputable section
namespace BrownianNeighbours


variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projection_square {a b c : ℝ} (a0 : 0 ≤ a) (ab : a < b) :
    ‖-c * (b-a) / Real.sqrt (b^2-a^2)‖ ^2 = c^2 * ((b-a)/(b+a)) := by
  have d : 0 < b-a := by linarith
  have s : 0 < b+a := by linarith
  have j : b^2-a^2 = (b-a)*(b+a) := by ring
  rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by rw [j]; positivity), j]
  field_simp

theorem projection_budget {ι : Type*} (R : E) (v : ι → E) (A : Finset ι)
    (o : Orthonormal ℝ v) (a b : ι → ℝ) (c : ℝ)
    (a0 : ∀ i, 0 ≤ a i) (ab : ∀ i, a i < b i)
    (mom : ∀ i, inner ℝ (v i) R = -c * (b i - a i) / Real.sqrt (b i ^2 - a i ^2)) :
    c^2 * ∑ i ∈ A, (b i - a i)/(b i + a i) ≤ ‖R‖^2 := by
  refine le_trans ?_ (Orthonormal.sum_inner_products_le R (s:=A) o)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mom, projection_square (a0 i) (ab i)]

theorem width_third {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (geom : 2*a ≤ b) :
    (1:ℝ)/3 ≤ (b-a)/(b+a) := by
  apply (le_div_iff₀ (by linarith : 0 < b+a)).mpr
  linarith

theorem finite_obstruction (c M : ℝ) (pos : 0 < c) :
    ∃ n : ℕ, ∀ (R : E) (v : Fin n → E) (a b : Fin n → ℝ), ‖R‖^2 ≤ M →
    Orthonormal ℝ v → (∀ i, 0 ≤ a i) → (∀ i, a i < b i) → (∀ i, 2*a i ≤ b i) →
    ¬ (∀ i, inner ℝ (v i) R = -c * (b i - a i) / Real.sqrt (b i ^2 - a i ^2)) := by
  obtain ⟨n,large⟩ := exists_nat_gt (3*M/(c^2))
  rw [div_lt_iff₀ (by positivity : 0 < c^2)] at large
  refine ⟨n, ?_⟩
  intro R v a b r o a0 ab geom mom
  have u := projection_budget R v Finset.univ o a b c a0 ab mom
  have l : (∑ _i : Fin n, (1:ℝ)/3) ≤ ∑ i, (b i - a i)/(b i + a i) :=
    Finset.sum_le_sum fun i _ => width_third (a0 i) (ab i) (geom i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at l
  linarith [mul_le_mul_of_nonneg_left l (sq_nonneg c)]

theorem covariance_difference (a b c : ℝ) :
    (-c*b - -c*a) / Real.sqrt (b^2-a^2) = -c * (b-a) / Real.sqrt (b^2-a^2) := by ring

theorem disjoint_steps {A B C D : E} (u : ℝ)
    (bc : inner ℝ B C = u) (bd : inner ℝ B D = u) (ac_ad : inner ℝ A C = inner ℝ A D) :
    inner ℝ (B-A) (D-C) = 0 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,bc,bd,ac_ad]
  ring

end BrownianNeighbours
