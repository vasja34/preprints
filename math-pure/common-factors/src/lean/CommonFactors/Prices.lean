module

public import CommonFactors.Graphs

@[expose] public section
noncomputable section
namespace CommonFactors


/-- Mean square difference of two uniforms on a common interval. -/
theorem reversal (w d cov : ℝ) (h : d = 2*(w^2/12) - 2*cov)
    (cs : -(w^2/12) ≤ cov) : d ≤ w^2/3 := by
  linarith

def cubeSum (ws : List ℝ) : ℝ := (ws.map (fun w => w^3)).sum

def weighted (ws : List (ℝ × ℝ)) : ℝ := (ws.map (fun z => z.1*z.2)).sum

theorem price (ws : List (ℝ × ℝ))
    (bound : ∀ z ∈ ws, 0 ≤ z.1 ∧ z.2 ≤ z.1^2/3) :
    weighted ws/2 ≤ cubeSum (ws.map Prod.fst)/6 := by
  induction ws with
  | nil => simp [cubeSum,weighted]
  | cons z tail ih =>
    obtain ⟨hp,hu⟩ := bound z List.mem_cons_self
    have rest := ih (fun u hu => bound u (List.mem_cons_of_mem _ hu))
    simp only [weighted,cubeSum,List.map_cons,List.sum_cons] at rest ⊢
    linarith [mul_le_mul_of_nonneg_left hu hp]

theorem cubes (a b : ℝ) : (a+b)^3 - (a^3 + b^3) = 3*a*b*(a+b) := by ring

theorem equal_grid (p n w : ℝ) (hn : 0 < n) (hw : w*n = 1-p) :
    n*w^3/6 = (1-p)^3/(6*n^2) := by
  rw [← hw]
  field_simp

theorem ordinary_gap (p a cost : ℝ) (ha : a ≤ (1-p)/2)
    (between : (1-p-a)*a^2/4 ≤ cost) : (1-p)*a^2/8 ≤ cost := by
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]

theorem diagonal_triangle (s e v y : ℝ) (h : y ≤ s-e+(v-s)) :
    e-(v-s) ≤ s-y := by linarith

theorem ceiling_bound (p c e : ℝ) (h : c = 1/12 - e/2)
    (hl : p^3/6 ≤ e) : c ≤ (1-p^3)/12 := by linarith

end CommonFactors
