module

public import LocalPrices.Rank

@[expose] public section
noncomputable section
namespace LocalPrices

def advance (x : ℤ × ℤ) (n : ℤ) : ℤ × ℤ :=
  (x.2-x.1,(n-1)*x.2-n*x.1)

def wedge (u v : ℤ × ℤ) := u.1*v.2-u.2*v.1

theorem det (n : ℤ) (u v : ℤ × ℤ) :
    wedge (advance u n) (advance v n) = wedge u v := by
  unfold wedge advance
  dsimp
  ring

theorem start (n : ℤ) :
    wedge (0,1) (1,n) = -1 ∧ wedge (1,n) (advance (0,1) n) = -1 := by
  simp [wedge, advance]

theorem resolve (u v z : ℤ × ℤ) (unit : wedge u v = -1) :
    wedge v z * u.1 + wedge z u * v.1 = z.1 ∧
    wedge v z * u.2 + wedge z u * v.2 = z.2 := by
  unfold wedge at *
  constructor
  · linarith [congrArg (fun x : ℤ => x*z.1) unit]
  · linarith [congrArg (fun x : ℤ => x*z.2) unit]

theorem step_relation (n a b : ℤ) :
    (advance (a,b) n).1=b-a ∧ (advance (a,b) n).2=n*(b-a)-b := by
  simp [advance]
  ring

theorem backwards (n d D : ℤ) : advance (n*d-D-d,n*d-D) n = (d,D) := by
  simp [advance]
  ring

theorem chord_gap (l h x : ℝ) (p : 0 < l) (q : l < h) (a : l < x) (b : x < h) :
    1/x < (h-x)/(h-l)/l + (x-l)/(h-l)/h := by
  have hx : 0 < x := p.trans a
  have hh : 0 < h := p.trans q
  have hg : 0 < h-l := sub_pos.mpr q
  have k : (h-x)/(h-l)/l + (x-l)/(h-l)/h - 1/x =
      (x-l)*(h-x)/(x*l*h) := by
    field_simp
    ring
  have s : 0 < (x-l)*(h-x)/(x*l*h) := by
    exact div_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)) (by positivity)
  linarith

theorem parabola (x r : ℝ) :
    (2*r+1)^2 - 4*x*(2*r+1-x) = (2*x-2*r-1)^2 := by ring

theorem relative_bound (x r : ℝ) (p : 0 < r)
    (lo : r ≤ x) (hi : x ≤ r+1) :
    1-r*(r+1)/(x*(2*r+1-x)) ≤ 1/(2*r+1)^2 := by
  have hx : 0 < x := p.trans_le lo
  have ht : 0 < 2*r+1-x := by linarith
  have lim := mul_nonneg (show 0 ≤ r*(r+1) by positivity) (sq_nonneg (2*x-2*r-1))
  have c : 0 < (2*r+1)^2 := by positivity
  have j : 1-1/(2*r+1)^2 = ((2*r+1)^2-1)/(2*r+1)^2 := by
    rw [sub_div,div_self c.ne']
  rw [sub_le_comm,j,div_le_div_iff₀ c (mul_pos hx ht)]
  linarith

end LocalPrices
