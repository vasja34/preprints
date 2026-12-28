module

public import TwoThresholds.Axes

@[expose] public section
noncomputable section
namespace TwoThresholds


theorem four_terms (l m h k w b u v : ℝ) (split : b=m-h-k) :
    36*l-7*u+2*v =
     24*(l-h)+7*(6*h+3*k-w-u)+3*(w-k)+2*(6*l+2*w+9*b-9*m+v) := by
  rw [split]
  ring

theorem rank_cost (l m h k w b u v : ℝ) (split : b=m-h-k)
    (incl : h ≤ l) (coord : k ≤ w)
    (deleted : u ≤ 6*h+3*k-w) (outside : 9*m-v ≤ 6*l+2*w+9*b) :
    7*u-2*v ≤ 36*l := by
  linarith

theorem slack (r s h k w b : ℝ) (split : b=8-h-k)
    (incl : h ≤ 3) (coord : k ≤ w)
    (deleted : 36*r ≤ 6*h+3*k-w)
    (outside : 72-36*(1+s) ≤ 18+2*w+9*b) :
    7*r-2*s ≤ 5 ∧ 3-h ≤ 3/2*(5-7*r+2*s) ∧ w-k ≤ 12*(5-7*r+2*s) := by
  constructor
  · linarith
  constructor <;> linarith

theorem rigid_rank (r s h k w b : ℝ) (split : b=8-h-k)
    (incl : h ≤ 3) (coord : k ≤ w)
    (deleted : 36*r ≤ 6*h+3*k-w)
    (outside : 72-36*(1+s) ≤ 18+2*w+9*b)
    (face : 7*r-2*s=5) : h=3 ∧ w=k ∧ b=4*(1-r-s) := by
  constructor
  · linarith
  constructor <;> linarith

theorem private_rank (r x y z : ℝ)
    (p : 2+x+y=4*r) (q : 2+y+z=4*r) (t : 2+x+z=4*r) :
    x=2*r-1 ∧ y=2*r-1 ∧ z=2*r-1 := by
  constructor
  · linarith
  constructor <;> linarith

theorem residual (r s : ℝ) (edge : 7*r-2*s=5) :
    8-3-9*(2*r-1)=4*(1-r-s) ∧ 2*(1-(2*r-1))-4*(1-r-s)=4*s := by
  constructor <;> linarith

def facet (r s : ℝ) := (7*r-2*s)/5

theorem pentagon_le (r s : ℝ) (bounds : r+s ≤ 1)
    (sloped : 7*r-2*s ≤ 5) : r ≤ 7/9 := by linarith

theorem equal_criteria (r s : ℝ) (full : r+s=1) :
    7*r-2*s ≤ 5 ↔ r ≤ 7/9 := by constructor <;> intro h <;> linarith

theorem upper_cone (r s : ℝ) (x : 0 ≤ facet r s)
    (y : 0 ≤ facet s r) (t : r+s ≤ 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
    r=a*(7/9)+b*(2/9) ∧ s=a*(2/9)+b*(7/9) := by
  refine ⟨facet r s,facet s r,x,y,?_,?_,?_⟩
  · unfold facet; linarith
  · unfold facet; ring
  · unfold facet; ring

theorem lower_cone (r s : ℝ) (b : 0 ≤ s) (z : facet s r ≤ 0)
    (h : facet r s ≤ 1) :
    ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a+c ≤ 1 ∧
    r=a*(5/7)+c*(7/9) ∧ s=c*(2/9) := by
  unfold facet at z h
  refine ⟨(14*r-49*s)/10,9*s/2,?_,?_,?_,?_,?_⟩
  all_goals linarith

theorem lift_tail (p q r s : ℝ) :
    2*(1/4)*q+2*(r/4)*(p-q) = (r*p+(1-r)*q)/2 ∧
    2*(3/4)*q+2*((1+s)/4)*(p-q)=p+q-((1-s)*p+s*q)/2 := by
  constructor <;> ring

theorem two_rows {G : Type*} [AddCommGroup G] (x y u v : G)
    (rows : (x=u ∧ y=v) ∨ (x=u ∧ x+y=u+v) ∨ (y=v ∧ x+y=u+v)) :
    x=u ∧ y=v := by
  rcases rows with h|⟨r,t⟩|⟨r,t⟩
  · exact h
  · rw [r] at t
    exact ⟨r,add_left_cancel t⟩
  · rw [r] at t
    exact ⟨add_right_cancel t,r⟩

theorem two_columns {G : Type*} [AddCommGroup G] (a b c d : G)
    (q : (c=0 ∧ d=0 ∧ c+a=0 ∧ d+b=0) ∨
         (c=0 ∧ d=0 ∧ c-b=0 ∧ d+(a+b)=0) ∨
         (c+a=0 ∧ d+b=0 ∧ c-b=0 ∧ d+(a+b)=0)) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  rcases q with ⟨h,i,j,k⟩|⟨h,i,j,k⟩|⟨h,i,j,k⟩
  · simp [h,i] at j k
    exact ⟨j,k,h,i⟩
  · simp [h,i] at j k
    simp [j] at k
    exact ⟨k,j,h,i⟩
  · rw [sub_eq_zero] at j
    have ha : a=0 := by
      rw [add_comm a b, ← add_assoc, i, zero_add] at k
      exact k
    simp [ha] at h
    simp [h] at j
    exact ⟨ha,j.symm,h,by simpa [j.symm] using i⟩

end TwoThresholds
