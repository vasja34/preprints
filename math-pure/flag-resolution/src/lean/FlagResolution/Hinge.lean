module

public import FlagResolution.Correlation

/-! # Affine cases and the excess at the positive-part function -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set Scores

def tent (y : ℝ) := max (2-|y|) 0 ^ 2 / 8

theorem tent_nn (y : ℝ) : 0 ≤ tent y := by unfold tent; positivity

theorem tent_symm (y : ℝ) : tent (-y) = tent y := by simp [tent]

theorem hinge_algebra {p y : ℝ} (hy : -2 ≤ y) (hu : y ≤ 2) (h : p ≤ (2+y)^2/8) :
    p - max y 0 ≤ tent y := by
  by_cases l : y ≤ 0
  · rw [tent,abs_of_nonpos l,max_eq_right l,max_eq_left (by linarith : 0 ≤ 2 - -y)]
    linarith
  · rw [tent,max_eq_left (le_of_not_ge l)]
    rw [abs_of_pos (lt_of_not_ge l),max_eq_left (sub_nonneg.mpr hu)]
    linarith

namespace Bit
variable {m : ℕ}

def sum (z : ℤ) (a b c : Bit m) (u : Space m) : ℝ := z + a.val u + b.val u + c.val u
def average (z : ℤ) (a b c : Bit m) : ℝ :=
  z + chance a.a a.x + chance b.a b.x + chance c.a c.x
def hinge (z : ℤ) (a b c : Bit m) := ∫ u, max (sum z a b c u) 0 ∂law m

variable (z : ℤ) (a b c : Bit m)

theorem sum_int : Integrable (sum z a b c) (law m) :=
  (((integrable_const (z:ℝ)).add a.int).add b.int).add c.int

theorem integral_sum : (∫ u, sum z a b c u ∂law m) = average z a b c := by
  unfold sum average
  have x : Integrable (fun u => (z:ℝ)+a.val u) (law m) := (integrable_const _).add a.int
  have y : Integrable (fun u => (z:ℝ)+a.val u+b.val u) (law m) := x.add b.int
  rw [integral_add y c.int,integral_add x b.int,integral_add (integrable_const (z:ℝ)) a.int,
    integral_const,probReal_univ,one_smul,a.integral,b.integral,c.integral]

theorem val_bounds (u : Space m) : a.val u ∈ Icc (0:ℝ) 1 := by
  classical
  unfold val
  rw [Set.indicator_apply]
  split <;> simp

theorem bounds (u : Space m) : (z:ℝ) ≤ sum z a b c u ∧ sum z a b c u ≤ z+3 := by
  unfold sum
  have h (d : Bit m) : 0 ≤ d.val u ∧ d.val u ≤ 1 := d.val_bounds _
  constructor <;> linarith [h a,h b,h c]

theorem avg_bounds : (z:ℝ) ≤ average z a b c ∧ average z a b c ≤ z+3 := by
  have e (d : Bit m) : 0 ≤ chance d.a d.x ∧ chance d.a d.x ≤ 1 := by
    obtain ⟨p,q⟩ := d.part_ok
    unfold chance
    split <;> constructor <;> linarith
  unfold average
  constructor <;> linarith [e a,e b,e c]

theorem positive : max (average z a b c) 0 ≤ hinge z a b c := by
  refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
  rw [← integral_sum]
  exact integral_mono (sum_int _ _ _ _) ((sum_int _ _ _ _).sup (integrable_const _))
    fun _ => le_max_left _ _

theorem no_left (h : 0 ≤ z) : hinge z a b c = max (average z a b c) 0 := by
  have p : (0:ℝ) ≤ z := by exact_mod_cast h
  rw [max_eq_left (p.trans (avg_bounds z a b c).1),hinge,← integral_sum]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u =>
    max_eq_left (p.trans (bounds _ _ _ _ u).1))

theorem no_right (h : z ≤ -3) : hinge z a b c = max (average z a b c) 0 := by
  have p : (z:ℝ)+3 ≤ 0 := by
    have : (z:ℝ) ≤ -3 := by exact_mod_cast h
    linarith
  rw [max_eq_right ((avg_bounds z a b c).2.trans p),hinge]
  simp_rw [fun u => max_eq_right ((bounds z a b c u).2.trans p)]
  exact integral_zero _ _

end Bit
end FlagResolution.Phase
