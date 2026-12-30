import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace Hidden

/-- sec:pair|The inverse image of the four-element field modulo two -/
def allowed (a b c d : ℤ) : Prop :=
  (b : ZMod 2) = c ∧ (a : ZMod 2) = c + (d : ZMod 2)

/-- sec:pair|Two rows acting on an integral column -/
def applyRows (a b c d x y : ℤ) := (a*x+b*y,c*x+d*y)

/-- thm:pair|Correct both parity defects using rows perpendicular to a primitive input -/
theorem correct (x y : ZMod 2) (h : x ≠ 0 ∨ y ≠ 0) (r s : ZMod 2) :
    ∃ u v : ZMod 2, u*x+v*y = r ∧ -u*y+v*y-v*x = s := by
  revert x y r s
  decide

/-- thm:pair|Every single integral input admits an allowed substitute for any matrix -/
theorem substitute (a b c d x y : ℤ) :
    ∃ A B C D : ℤ, allowed A B C D ∧ applyRows A B C D x y = applyRows a b c d x y := by
  by_cases hp : (x : ZMod 2) ≠ 0 ∨ (y : ZMod 2) ≠ 0
  · obtain ⟨u,v,hu,hv⟩ := correct x y hp ((c : ZMod 2)-b) ((c : ZMod 2)+d-a)
    refine ⟨a-u.val*y,b+u.val*x,c-v.val*y,d+v.val*x,?_,?_⟩
    · unfold allowed
      push_cast
      simp only [ZMod.natCast_zmod_val]
      constructor
      · calc
          _ = (u*x+v*y)+b-v*y := by ring
          _ = _ := by rw [hu]; ring
      · calc
          _ = (-u*y+v*y-v*x)+a-v*y+v*x := by ring
          _ = _ := by rw [hv]; ring
    · unfold applyRows
      congr 1 <;> ring
  · push Not at hp
    have ex := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hp.1
    have ey := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hp.2
    obtain ⟨i,hi⟩ := ex
    obtain ⟨j,hj⟩ := ey
    norm_num at hi hj
    by_cases hz : x = 0 ∧ y = 0
    · exact ⟨0,0,0,0,by simp [allowed],by simp [applyRows,hz]⟩
    obtain ⟨A,B,C,D,ok,h⟩ := substitute a b c d i j
    refine ⟨A,B,C,D,ok,?_⟩
    rw [hi,hj]
    simp only [applyRows, Prod.mk.injEq] at h ⊢
    constructor
    · linear_combination 2 * h.1
    · linear_combination 2 * h.2
termination_by x.natAbs + y.natAbs
decreasing_by omega

/-- thm:pair|The four entries required of a square equal to negative identity -/
def turn (a b c d : ℤ) : Prop :=
  a*a+b*c = -1 ∧ a*b+b*d = 0 ∧ c*a+d*c = 0 ∧ c*b+d*d = -1

/-- thm:pair|The unrestricted plane admits an integral quarter turn -/
theorem positive : turn 0 (-1) 1 0 := by norm_num [turn]

/-- thm:pair|A quarter turn can never satisfy the two binary field constraints -/
theorem negative (a b c d : ℤ) (ok : allowed a b c d) : ¬turn a b c d := by
  intro ht
  have e : b ≠ 0 := by
    intro hb
    have t := ht.1
    rw [hb,zero_mul,add_zero] at t
    have h := mul_self_nonneg a
    omega
  have tr : a+d = 0 := by
    apply (mul_eq_zero.mp (show b*(a+d) = 0 by rw [mul_add,mul_comm b a]; exact ht.2.1)).resolve_left e
  have ha : (a : ZMod 2) + d = 0 := by rw [← Int.cast_add,tr,Int.cast_zero]
  have hc : (c : ZMod 2) = 0 := by
    have solve : ∀ x y z : ZMod 2, x+z=0 → x=y+z → y=0 := by decide
    exact solve a c d ha ok.2
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp (ok.1.trans hc)
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp hc
  norm_num at hm hn
  have r : (a : ZMod 4) * a + (b : ZMod 4) * c = -1 := by
    rw [← Int.cast_mul,← Int.cast_mul,← Int.cast_add,ht.1,Int.cast_neg,Int.cast_one]
  rw [hm,hn] at r
  push_cast at r
  have no : ∀ x y z : ZMod 4, x*x + 2*y*(2*z) ≠ -1 := by decide
  exact no a m n r

end Hidden
