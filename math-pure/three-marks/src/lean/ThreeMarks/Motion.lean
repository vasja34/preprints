module

public import ThreeMarks.Rank

@[expose] public section
noncomputable section
namespace ThreeMarks


def shiftedHeights (m h y : ℤ) := (h, y, h + y + m)
theorem even_heights (m h : ℤ) : shiftedHeights m h (-h) = (h,-h,m) := by
  simp [shiftedHeights]
theorem odd_heights (m h : ℤ) : shiftedHeights m h (-m) = (h,-m,h) := by
  simp [shiftedHeights, add_right_comm]

def mix (N x y : ℤ) := (x + N*y, N*x + (1+N^2)*y)

def unmix (N a b : ℤ) := ((1+N^2)*a-N*b, b-N*a)

theorem mix_inverse (N x y : ℤ) :
    unmix N (mix N x y).1 (mix N x y).2 = (x,y) := by
  simp only [unmix, mix, Prod.mk.injEq]
  constructor <;> ring

theorem inverse_mix (N x y : ℤ) :
    mix N (unmix N x y).1 (unmix N x y).2 = (x,y) := by
  simp only [unmix, mix, Prod.mk.injEq]
  constructor <;> ring

theorem invisible_mix (N x y : ℤ) : N ∣ (mix N x y).1 - x ∧ N ∣ (mix N x y).2 - y := by
  refine ⟨⟨y,?_⟩,⟨x+N*y,?_⟩⟩ <;> simp only [mix] <;> ring

theorem cross_bound (x y : ℝ) (hx : 2 ≤ x) (hy : 4 ≤ y) :
    2+x*y ≤ (5/4)*(x*y) := by nlinarith

theorem third_transverse (x y u v N : ℝ) (hx : 2 ≤ x) (hy : 4 ≤ y)
    (hu : 2 ≤ u) (hv : 4 ≤ v) (hn : 1 ≤ N) :
    (2+x*v)*(2+u*y) < (1+N^2)*(2+x*y)*(2+u*v) := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  calc (2+x*v)*(2+u*y)
    _ ≤ (5/4*(x*v))*(5/4*(u*y)) :=
      mul_le_mul (cross_bound x v hx hv) (cross_bound u y hu hy) (by positivity) (by positivity)
    _ = (25/16)*(x*y)*(u*v) := by ring
    _ < 2*(x*y)*(u*v) := by gcongr; norm_num
    _ ≤ (1+N^2)*(2+x*y)*(2+u*v) := by gcongr <;> nlinarith

theorem first_transverse (N : ℝ) (hn : 1 ≤ N) : 1*1 < (1+N^2)*1*1 := by nlinarith

theorem reduced_equations (a b t A B C D : ℝ)
    (pair : 0 < D) (det : B*C < t*A*D)
    (one : b*B = a*D) (two : t*b*A = a*C) :
    a = 0 ∧ b = 0 := by
  have q : b * (t*A*D - B*C) = 0 := by
    linear_combination D * two - C * one
  have h := (mul_eq_zero.mp q).resolve_right (sub_pos.mpr det).ne'
  rw [h,zero_mul] at one
  exact ⟨(mul_eq_zero.mp one.symm).resolve_right pair.ne',h⟩

theorem two_sided_modulus (l : ℤ) : (l^2-1) ∣ l*l-1 := by rw [sq]
theorem two_sided_distance (l : ℤ) (hl : 2 ≤ l) : 1-l*l ≠ 0 := by nlinarith

end ThreeMarks
