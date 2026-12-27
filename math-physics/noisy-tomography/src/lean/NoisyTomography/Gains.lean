import NoisyTomography.Threshold

/-! Upper estimates for fitted data, the loss norm and a comparison from exact data. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {α : Type} [Fintype α] {v w : Vec α}

def size (v : Vec α) := √(normSq v)

theorem size_sq (v : Vec α) : size v ^ 2 = normSq v := Real.sq_sqrt (Certificate.norm_nonneg _)

theorem size_nn (v : Vec α) : 0 ≤ size v := Real.sqrt_nonneg _

theorem size_zero : size v = 0 ↔ v = 0 := by
  rw [size, Real.sqrt_eq_zero (Certificate.norm_nonneg _), norm_zero]

theorem size_scale (v : Vec α) {r : ℝ} (hr : 0 ≤ r) :
    size (r • v) = r * size v := by
  rw [size,size,norm_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]

theorem dot_size (v w : Vec α) : v ⬝ᵥ w ≤ size v * size w := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _) (size_nn _))
  rw [mul_pow,size_sq,size_sq]
  exact dot_bound v w

theorem size_triangle (v w : Vec α) : size (v+w) ≤ size v + size w := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nn _) (size_nn _))
  rw [add_sq,size_sq,size_sq,size_sq,norm_dot,norm_dot,norm_dot,add_dotProduct,
    dotProduct_add,dotProduct_add,dotProduct_comm w v]
  linarith only [dot_size v w]

theorem size_sub (v w : Vec α) : size (v-w) ≤ size v + size w := by
  have e : size (-w) = size w := by simp [size,normSq]
  simpa only [e,sub_eq_add_neg] using size_triangle v (-w)

theorem mul_gain {x b c : ℝ} (hp : 0 ≤ b) (hx : 0 ≤ x) (ha : c*x^2 ≤ b*x) :
    c*x ≤ b := by
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx,mul_zero]; exact hp
  apply le_of_mul_le_mul_right _ hx
  rwa [mul_assoc,← sq]

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


theorem Sharp.bound (h : Sharp V γ) (hl : γ < l) (hx : Xᵀ = X)
    (hs : quadratic V l X X ≤ l * (y ⬝ᵥ values V X)) :
    size (values V X) ≤ l/(l-γ) * size y ∧
    √(quadratic V l X X) ≤ l/√(l-γ) * size y := by
  have hp := h.pos.trans hl
  have hd := sub_pos.mpr hl
  have hu := mul_nonneg hp.le (size_nn y)
  have b : quadratic V l X X ≤ (l * size y) * size (values V X) := by
    rw [mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left (dot_size _ _) hp.le)
  have c := h.control l hx
  rw [← size_sq] at c
  have m := mul_gain hu (size_nn _) (c.trans b)
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm]
    exact m
  · rw [div_mul_eq_mul_div,le_div_iff₀ (Real.sqrt_pos.mpr hd)]
    apply le_of_sq_le_sq _ hu
    rw [mul_pow,Real.sq_sqrt ((h.admissible hl.le).lower _ hx), Real.sq_sqrt hd.le]
    exact (mul_le_mul_of_nonneg_right b hd.le).trans (by
      rw [mul_assoc, mul_comm (size _), sq]; exact mul_le_mul_of_nonneg_left m hu)

theorem Fits.gains (hx : Fits V l y X) (hd : Fits V l z Y) (h : Sharp V γ) (hl : γ < l) :
    size (values V X - values V Y) ≤ l/(l-γ) * size (y-z) ∧
    √(quadratic V l (X-Y) (X-Y)) ≤ l/√(l-γ) * size (y-z) := by
  rw [← values_sub]
  exact h.bound hl (by rw [transpose_sub,symmetric hx.1,symmetric hd.1])
    ((le_add_of_nonneg_right (gap_nonneg hx.1 hd.1)).trans_eq (hx.secant hd))

theorem Fits.pure_gains (hx : Fits V l y X) (hg : G ∈ model ι) (h : Sharp V γ) (hl : γ ≤ l) :
    size (values V X - values V G) ≤ 2*l/(2*l-γ) * size (y-values V G) ∧
    √(quadratic V (2*l) (X-G) (X-G)) ≤ 2*l/√(2*l-γ) * size (y-values V G) := by
  rw [← values_sub]
  exact h.bound (by linarith [h.pos]) (by rw [transpose_sub,symmetric hx.1,symmetric hg.1])
    (hx.anchored (h.admissible hl) hg)

theorem Fits.twice (hx : Fits V l y X) (hg : G ∈ model ι) (h : Sharp V γ) (hl : γ ≤ l) :
    size (values V X-values V G) ≤ 2*size (y-values V G) := by
  apply (hx.pure_gains hg h hl).1.trans
  apply mul_le_mul_of_nonneg_right _ (size_nn _)
  rw [div_le_iff₀ (by linarith [h.pos] : 0 < 2*l-γ)]
  linarith

end NoisyTomography
