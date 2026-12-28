module

public import MessageCurve.Rank
public import MessageCurve.Chain
public import MessageCurve.Dual
public import MessageCurve.Scan
public import MessageCurve.Gap

@[expose] public section
noncomputable section
namespace MessageCurve

namespace Reader

def billA (a b c d t : ℝ) :=
  charge (a+b+c) t + charge (a+d) t + charge (b+d) t + charge c t

def billB (a b c d t : ℝ) :=
  charge d t + charge (a+b+d) t + charge (a+c) t + charge (b+c) t

theorem unchanged (a b c d : ℝ) :
    (a+b+c)^2 + (a+d)^2 + (b+d)^2 + c^2 =
    d^2 + (a+b+d)^2 + (a+c)^2 + (b+c)^2 := by ring

def oldA : ℝ := billA 2 2 4 2 0
def oldB : ℝ := billB 2 2 4 2 0
def firstA : ℝ := max (2+2+4) (max (2+2) (max (2+2) 4))
def firstB : ℝ := max 2 (max (2+2+2) (max (2+4) (2+4)))
def newA : ℝ := billA 2 2 4 2 6
def newB : ℝ := billB 2 2 4 2 6
def rateB : ℝ := billB (16/6) (16/6) (23/6) (7/6) (35/6)

def aboveA : ℝ :=
  (billA 2 2 4 2 (13/2)-2*billA 2 2 4 2 7+billA 2 2 4 2 (15/2))/(1/2)^2-4

def aboveB : ℝ :=
  (billB 2 2 4 2 (13/2)-2*billB 2 2 4 2 7+billB 2 2 4 2 (15/2))/(1/2)^2-4

theorem unprobed : oldA = 112 := by
  norm_num [oldA,billA,charge,headHeight,footHeight]

theorem unprobed_b : oldB = oldA := by
  rw [unprobed]
  norm_num [oldB,billB,charge,headHeight,footHeight]

theorem announcement : firstA = 8 := by norm_num [firstA, max_def]
theorem other : firstB = 6 := by norm_num [firstB,max_def]
theorem probed : newB = 248 := by norm_num [newB,billB,charge,headHeight,footHeight]
theorem full_a : newA = 250 := by norm_num [newA,billA,charge,headHeight,footHeight]
theorem separated : rateB = 760 / 3 := by norm_num [rateB,billB,charge,headHeight,footHeight]
theorem reversal : newB < newA ∧ newA < rateB := by rw [probed,full_a,separated]; norm_num

theorem left_scan : aboveA = 1 := by
  norm_num [aboveA,billA,charge,headHeight,footHeight]
theorem right_scan : aboveB = 0 := by
  norm_num [aboveB,billB,charge,headHeight,footHeight]

theorem payments_a :
    headHeight 8 6 + headHeight 4 6 = 13 ∧
    2*headHeight 4 6 = 10 ∧ footHeight 8 6 + 3*footHeight 4 6 = 21 := by
  norm_num [headHeight,footHeight]

theorem payments_b :
    2*headHeight (39/6) (35/6) = 13 ∧
    headHeight (7/6) (35/6) + headHeight (39/6) (35/6) = 10 ∧
    footHeight (7/6) (35/6) + 3*footHeight (39/6) (35/6) = 21 := by
  norm_num [headHeight,footHeight]

theorem nonlinear (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let k := max (x/3) (y/2)
    let z := max (x-k) 0
    0 ≤ z/3 ∧ 0 ≤ k-z/2 ∧ x ≤ k+z ∧ y ≤ 2*k ∧
    z*(k+z-x) = 0 ∧ (k-z/2)*(2*k-y) = 0 ∧
    3*(z/3)*x + (k-z/2)*y = 2*k^2+z^2 := by
  dsimp
  simp only [max_def]
  split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Reader
end MessageCurve
