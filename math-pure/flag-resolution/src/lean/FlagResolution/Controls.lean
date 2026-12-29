module

public import FlagResolution.Improvement

/-! # A sharp example and a counterexample without divisibility by three -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Scores

theorem half_count : error 6 1 (-1/2) (-1/4) (-1/4) = 1/24 := by
  have e := coincidence 0 1 (show (0:ℝ) < 1 by norm_num)
  norm_num [shift,tent] at e
  linarith

theorem one_cell :
    2*error 1 1 (-1/3) (-1/3) (-1/3) = 2/3 ∧ tent (shift 1 1 1) < 2/3 := by
  have x : |(-1/3:ℝ)| < 1 := by norm_num
  let b := bit one_pos (show 0 < 1 by decide) x
  have off : b.offset b b = -1 := by
    norm_num [b,Bit.offset,bit,bucket,base,cell,distance]
  have p : chance b.a b.x = 1/3 := by
    norm_num [b,bit,chance,part,cell,distance]
  have avg : Bit.average (-1) b b b = 0 := by norm_num [Bit.average,p]
  have f : (fun u => max (Bit.sum (-1) b b b u) 0) = fun u => 2*b.val u := by
    funext u
    by_cases e : u ∈ b.event <;> norm_num [Bit.sum,Bit.val,e]
  have k := inner one_pos (show 0 < 1 by decide) x x x
  change 2*(↑(1:ℕ):ℝ)*error _ _ _ _ _ =
    Bit.hinge (b.offset b b) b b b - max (Bit.average (b.offset b b) b b b) 0 at k
  rw [off,avg,Bit.hinge,f,integral_const_mul,b.integral,p] at k
  norm_num at k
  exact ⟨by linarith,by norm_num [shift,tent]⟩

end FlagResolution.Phase
