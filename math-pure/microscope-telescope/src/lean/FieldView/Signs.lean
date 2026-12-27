module

public import FieldView.Repair
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! The two columns are a literal intersection in two copies and the
quotient remainder. They are not two claims of independence. -/
namespace FieldView
noncomputable section
open Finset

def upper (u v : ℕ → ℝ) (i : ℕ) := (u i + v i)/2
def lower (p u v : ℕ → ℝ) (i : ℕ) := p i - upper u v i

theorem columns {n : ℕ} {p u v : ℕ → ℝ} (h : Reports n p u v) :
    Feasible n p (upper u v) (lower p u v) := by
  have up {i : ℕ} (hi : i < n) :
      0 ≤ jump (upper u v) i ∧ jump (upper u v) i ≤ jump p i := by
    have a := h.left.grows i hi
    have b := h.right.grows i hi
    have c := h.subleft i hi
    have d := h.subright i hi
    unfold jump at *
    unfold upper
    constructor <;> linarith
  refine ⟨⟨?_,?_,fun _ hi => (up hi).1⟩,⟨?_,?_,?_⟩,?_⟩
  · simp [upper,h.left.start,h.right.start]
  · unfold upper
    rw [h.left.finish,h.right.finish]
    norm_num
  · simp [lower,upper,h.mass.start,h.left.start,h.right.start]
  · unfold lower upper
    rw [h.mass.finish,h.left.finish,h.right.finish]
    norm_num
  · intro i hi
    have t := (up hi).2
    unfold jump at *
    unfold lower
    linarith
  · intro i _
    unfold lower
    ring

theorem swapped_fails {p u v : ℕ → ℝ} {i : ℕ} (h : u i + v i < p i) :
    upper u v i + upper v u i < p i := by
  unfold upper
  linarith

/-- Bins are 0 through n−1. The coefficient of the first gap is the empty
mass. The remaining coefficients are the ordered cumulative tails. -/
def gaps (z : ℕ → ℝ) (i : ℕ) := z (i-1) - z i
def moment (n : ℕ) (z a : ℕ → ℝ) := ∑ i ∈ range n, z i * jump a i

theorem summation (n : ℕ) (z a : ℕ → ℝ) (h : a 0 = 0) :
    moment n z a = z (n-1) * a n + ∑ i ∈ range n, gaps z i * a i := by
  induction n with
  | zero => simp [moment,h]
  | succ n ih =>
    unfold moment at *
    rw [sum_range_succ,ih,sum_range_succ]
    unfold gaps jump
    simp only [Nat.add_sub_cancel]
    ring

theorem moment_difference {n : ℕ} (z a b : ℕ → ℝ)
    (ha : a 0 = 0) (hb : b 0 = 0) (last : a n = b n) :
    moment n z a - moment n z b = ∑ i ∈ range n, gaps z i * (a i - b i) := by
  rw [summation n z a ha,summation n z b hb,last,add_sub_add_left_eq_sub,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => (mul_sub _ _ _).symm

theorem sign_moment {n : ℕ} {p u v : ℕ → ℝ} (z : ℕ → ℝ) (h : Reports n p u v) :
    moment n z (upper u v) - moment n z (lower p u v) = -area n (gaps z) p u v := by
  have ok := columns h
  rw [moment_difference z _ _ ok.first.start ok.second.start
    (ok.first.finish.trans ok.second.finish.symm)]
  unfold area
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold lower upper
  ring

def shiftedSquare (n : ℕ) (z a b : ℕ → ℝ) (s : ℝ) :=
  ∑ i ∈ range n, ((z i+s)^2 * jump a i + (z i-s)^2 * jump b i)

theorem two_interventions {n : ℕ} {p u v : ℕ → ℝ} (z : ℕ → ℝ) (s : ℝ)
    (h : Reports n p u v) :
    shiftedSquare n z (upper u v) (lower p u v) (-s) -
      shiftedSquare n z (upper u v) (lower p u v) s = 4*s*area n (gaps z) p u v := by
  have hm := sign_moment z h
  rw [← neg_neg (area n (gaps z) p u v), ← hm]
  unfold shiftedSquare moment
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_neg_distrib,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem sign_mean {n : ℕ} {p u v : ℕ → ℝ} (z : ℕ → ℝ) (s : ℝ)
    (h : Reports n p u v) :
    (∑ i ∈ range n, ((z i+s) * jump (upper u v) i +
          (z i-s)*jump (lower p u v) i)) = moment n z p := by
  have ok := columns h
  have zeroMean : (∑ i ∈ range n, (jump (upper u v) i - jump (lower p u v) i)) = 0 := by
    have step (a : ℕ → ℝ) : (∑ i ∈ range n, jump a i) = a n - a 0 := by
      exact sum_range_sub a n
    rw [sum_sub_distrib,step,step,ok.first.finish,ok.second.finish,
        ok.first.start,ok.second.start]
    ring
  have e := congrArg (fun x => s*x) zeroMean
  rw [mul_sum,mul_zero] at e
  refine Eq.trans ?_ (show moment n z p +
      ∑ i ∈ range n, s * (jump (upper u v) i - jump (lower p u v) i) =
        moment n z p by rw [e,add_zero])
  unfold moment
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold jump lower
  ring

theorem variance_difference {n : ℕ} {p u v : ℕ → ℝ} (z : ℕ → ℝ) (s : ℝ)
    (h : Reports n p u v) :
    (shiftedSquare n z (upper u v) (lower p u v) (-s) - (moment n z p)^2) -
    (shiftedSquare n z (upper u v) (lower p u v) s - (moment n z p)^2) =
    4*s*area n (gaps z) p u v := by
  linarith [two_interventions z s h]

end
end FieldView
