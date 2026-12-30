import SplitArithmetic.Windows

/-! Read the two-coordinate order in two ways, by composition and
by multiplicative index. The unit orients a square observation. -/
namespace SplitArithmetic

def times (t n : ℤ) (x y : Plane) : Plane :=
  (x.1*y.1-n*x.2*y.2, x.1*y.2+x.2*y.1+t*x.2*y.2)
def bar (t : ℤ) (x : Plane) : Plane := (x.1+t*x.2,-x.2)
def rep (T : Op) (x : Plane) := mix T x.1 x.2

theorem represents {T : Op} (h : 0 < delta T) :
    Function.Injective (rep T) ∧
    (∀ S, Generated T S ↔ ∃ x, S = rep T x) ∧
    (∀ x y, rep T (times (trace T) (det T) x y) = compose (rep T x) (rep T y)) := by
  refine ⟨?_,?_,fun x y => (combination _ _ _ _ _).symm⟩
  · intro x y e
    obtain ⟨a,b⟩ := (coefficients (nonzero_corners h).1 _ _ _ _).mp e
    exact Prod.ext a b
  intro S
  rw [normal_form]
  exact ⟨fun ⟨a,b,e⟩ => ⟨(a,b),e⟩,fun ⟨v,e⟩ => ⟨_,_,e⟩⟩

theorem norm_product (t n : ℤ) (x y : Plane) :
    times t n x (bar t x) = (valueAt t n x,0) ∧
    valueAt t n (times t n x y) = valueAt t n x * valueAt t n y ∧
    times t n right x = x ∧ times t n x right = x := by
  refine ⟨?_,?_,?_,?_⟩
  · ext <;> simp only [times,bar,valueAt] <;> ring
  · unfold times valueAt;dsimp;ring
  · ext <;> simp [times,right]
  ext <;> simp [times,right]

theorem pairing (T : Op) :
    2*trace (compose T T) - trace T ^ 2 = -delta T := by
  unfold delta trace compose det
  dsimp
  ring

theorem polarize (t n : ℤ) (x : Plane) :
    valueAt t n (x+right)-valueAt t n x-1 = 2*x.1+t*x.2 := by
  simp [valueAt,right]
  ring

theorem read_window {t n : ℤ} (v : reduced t n) (R : ℤ) (x : Plane) :
    let l := valueAt t n (x+right)-valueAt t n x-1
    x ∈ window t (4*n-t^2) R ↔
      4*valueAt t n x-l^2 ≤ 4*R^2 ∧ |l| ≤ 2*R := by
  have a := reduced_positive v
  rcases x with ⟨x,y⟩
  dsimp only
  rw [polarize,clear_norm,add_sub_cancel_left,drawn (by omega : 0 < 4*n-t^2)]

end SplitArithmetic
