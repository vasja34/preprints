import NoisyTomography.Example
import NoisyTomography.Consequences

/-! The uniform Lipschitz bound of restoration is sharp on positive inputs. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

namespace Bench
variable {s t : ℝ}

theorem turn_two (a b : ℝ) : turn (two a b) = two b a := by
  ext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [turn,two,Matrix.J,Matrix.mul_apply,OneMode,Fintype.sum_sum_type]

theorem two_restore (a b : ℝ) :
    restore (two a b) = two (root 1 (a-b)) (root 1 (b-a)) := by
  have p := (root_positive one_pos (a-b)).1
  have q := (root_positive one_pos (b-a)).1
  apply inverse_injective (restore_pd _) (two_pos p q)
  rw [odd_identity (X := two a b) (diagonal_transpose _),turn_two,two_inv p q]
  have x := root_equation one_pos (a-b)
  have y := root_equation one_pos (b-a)
  simp only [one_mul] at x y
  ext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [two,x,y]

theorem same_exchange (t : ℝ) :
    restore (two (2*t) t) - restore (two t (2*t)) = two (2*t) t - two t (2*t) := by
  rw [two_restore,two_restore]
  have e : (2*t-t)^2 = (t-2*t)^2 := by ring
  ext i j
  rcases i with (i|i) <;> rcases j with (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [two,root,e] <;> ring

theorem two_dist (a b c d : ℝ) :
    froSq (two a b-two c d) = (a-c)^2+(b-d)^2 := by
  simp [fro_sum,two,Fintype.sum_sum_type,OneMode]

theorem sharp_restore (c : ℝ) (hc : c < 2) :
    ∃ X Y : Form OneMode, X.PosDef ∧ Y.PosDef ∧
      c * froSq (X-Y) < froSq (restore X-restore Y) := by
  let s := 2+4/(2-c)
  have p : 0 < 2-c := by linarith
  have a : 1 < s := by unfold s; linarith [show 0 < 4/(2-c) by positivity]
  have b : 0 < s := by linarith
  let d := (s+s⁻¹)/2
  have pd : 0 < d := by unfold d; positivity
  refine ⟨two s s⁻¹,two d d,two_pos b (by positivity),two_pos pd pd,?_⟩
  have hg : two s s⁻¹ ∈ model OneMode := by
    apply pure_test (two_pos b (by positivity))
    rw [turn_two,two_inv b (by positivity),inv_inv]
  rw [fixes_pure hg,two_restore d d,sub_self,
    show root 1 0 = 1 by norm_num [root],two_dist,two_dist]
  have v : 4 ≤ (2-c)*s := by
    have e : (2-c)*s = (2-c)*2+4 := by unfold s; field_simp
    linarith
  have w : 0 < 2*(s^2+1)-c*(s+1)^2 := by
    have j : 0 < (2-c)*(s+1)^2 - 4*s := by
      nlinarith only [p,v,mul_le_mul_of_nonneg_right v b.le]
    linarith
  have m := mul_pos (sq_pos_of_pos (sub_pos.mpr a)) w
  unfold d
  field_simp
  linarith only [m]

end Bench
end NoisyTomography
