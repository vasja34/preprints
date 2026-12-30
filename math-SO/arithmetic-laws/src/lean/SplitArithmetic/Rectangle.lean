import SplitArithmetic.Order
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity

/-! A finite, exact search for *any* generating class. Retain both
signs of a minimizer. No presumed upper bound on a unit is needed. -/
namespace SplitArithmetic
open Finset

def fee (T : Op) (v : Plane) := |form T v|

theorem area_formula (T : Op) (v : Plane) :
    form T v = T.c*v.1^2 + (T.d-T.a)*v.1*v.2 - T.b*v.2^2 := by
  simp only [form, wedge, act]
  ring

theorem along_first (T : Op) (v : Plane) :
    -4*T.b*form T v = ((T.d-T.a)*v.1 - 2*T.b*v.2)^2 + delta T * v.1^2 := by
  rw [area_formula, spread]
  ring

theorem along_second (T : Op) (v : Plane) :
    4*T.c*form T v = (2*T.c*v.1+(T.d-T.a)*v.2)^2 + delta T * v.2^2 := by
  rw [area_formula, spread]
  ring

theorem fee_bounds (T : Op) (v : Plane) {H : ℤ} (h : fee T v ≤ H) :
    delta T * v.1^2 ≤ 4*|T.b| * H ∧ delta T * v.2^2 ≤ 4*|T.c| * H := by
  have bound (a : ℤ) : 4*a*form T v ≤ 4*|a| * H := by
    apply le_trans (le_abs_self _)
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ) < 4)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have first := bound (-T.b)
  rw [mul_neg, ← neg_mul, abs_neg, along_first] at first
  have second := bound T.c
  rw [along_second] at second
  exact ⟨le_trans (le_add_of_nonneg_left (sq_nonneg _)) first,
    le_trans (le_add_of_nonneg_left (sq_nonneg _)) second⟩

theorem definite {T : Op} (h : 0 < delta T) {v : Plane} (g : v ≠ 0) :
    0 < fee T v := by
  by_contra! no
  obtain ⟨x,y⟩ := fee_bounds T v no
  rw [mul_zero] at x y
  apply g
  apply Prod.ext
  · exact Classical.byContradiction fun a => (mul_pos h (sq_pos_of_ne_zero a)).not_ge x
  exact Classical.byContradiction fun a => (mul_pos h (sq_pos_of_ne_zero a)).not_ge y

theorem fee_index {T : Op} (h : 0 < delta T) {v : Plane} (g : v ≠ 0) :
    (indexOf (evaluate T v) : ℤ) = fee T v := by
  have a := abs_pos.mp (definite h g)
  rw [evaluation_index T v a, Int.natCast_natAbs]
  rfl

def side (D R : ℤ) :=
  (Icc (-R) R).filter fun x => D*x^2 ≤ R

theorem on_side {D R x : ℤ} (hd : 0 < D) :
    x ∈ side D R ↔ D*x^2 ≤ R := by
  rw [side, mem_filter, mem_Icc]
  have l : x^2 ≤ D*x^2 := le_mul_of_one_le_left (sq_nonneg _) hd
  exact ⟨fun h => h.2, fun h => ⟨by constructor <;> nlinarith [Int.le_self_sq x, Int.le_self_sq (-x)],h⟩⟩

def candidates (T : Op) (N : ℤ) : Finset Plane :=
  ((side (delta T) (4*|T.b| * N)) ×ˢ (side (delta T) (4*|T.c| * N))).erase 0

theorem exhaustive {T : Op} (h : 0 < delta T) {v : Plane} (g : v ≠ 0) {N : ℤ}
    (a : fee T v ≤ N) : v ∈ candidates T N := by
  rw [candidates, mem_erase, mem_product, on_side h, on_side h]
  exact ⟨g, fee_bounds T v a⟩

theorem exact_search {T : Op} (h : 0 < delta T) :
    (∃ v, reachAll T v) ↔ ∃ v ∈ candidates T 1, fee T v = 1 := by
  constructor
  · rintro ⟨v,g⟩
    have k := (eval_test T v).mp g
    have a : v ≠ 0 := by rintro rfl; simp [form, wedge] at k
    exact ⟨v, exhaustive h a k.le, k⟩
  rintro ⟨v,_,p⟩
  exact ⟨v, (eval_test _ _).mpr p⟩

def startBound (T : Op) := min |T.b| |T.c|

theorem first_try (T : Op) : ∃ v ≠ 0, fee T v = startBound T := by
  rcases le_total |T.b| |T.c| with e | e
  · exact ⟨up,by decide,by simp [startBound,min_eq_left e,fee,area_formula,up]⟩
  exact ⟨right,by decide,by simp [startBound,min_eq_right e,fee,area_formula,right]⟩

theorem best_start {T : Op} (h : 0 < delta T) :
    ∃ v ∈ candidates T (startBound T), ∀ w ≠ 0, fee T v ≤ fee T w := by
  obtain ⟨p,b,g⟩ := first_try T
  have a := exhaustive h b g.le
  obtain ⟨v,hv,k⟩ := exists_min_image (candidates T (startBound T)) (fee T) ⟨p,a⟩
  refine ⟨v,hv,fun w nw => ?_⟩
  rcases le_total (fee T w) (startBound T) with le | le
  · exact k _ (exhaustive h nw le)
  exact (k p a).trans (g.le.trans le)

end SplitArithmetic
