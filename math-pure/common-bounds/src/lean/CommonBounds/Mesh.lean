module

public import CommonBounds.Alternate
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt

/-! # Interpolation and a curvature allowance on an auxiliary grid -/

@[expose] public section
noncomputable section
namespace CommonBounds

def Node (k : ℕ) (x : ℝ) := UnitPt x ∧ ∃ i : ℕ, x*k=i
def leftIndex (k : ℕ) (x : ℝ) := if x < 1 then ⌊x*k⌋₊ else k-1
def leftNode (k : ℕ) (x : ℝ) := (leftIndex k x:ℝ)/k
def rightNode (k : ℕ) (x : ℝ) := ((leftIndex k x:ℝ)+1)/k
def GridBend (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y z⦄, Node k x → Node k y → Node k z → x < y → y < z → Chord f x y z

structure Cell (k : ℕ) (x l r : ℝ) : Prop where
  left : Node k l
  right : Node k r
  lo : l ≤ x
  hi : x ≤ r
  len : (r-l)*k = 1

def blend (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  (k:ℝ)*((rightNode k x-x)*f (leftNode k x)+(x-leftNode k x)*f (rightNode k x))
def bilinear (k : ℕ) (F : Sheet) (x y : ℝ) :=
  blend k (fun u => blend k (fun t => F t u) x) y

variable {k : ℕ} {l r x y z p b : ℝ} {f g : ℝ → ℝ}

theorem Node.gap (h : 0 < k) (i : Node k x) (j : Node k y) (m : x < y) :
    1 ≤ (y-x)*k := by
  obtain ⟨s,q⟩ := i.2
  obtain ⟨t,w⟩ := j.2
  have lt : s < t := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [← q,← w]
    exact mul_lt_mul_of_pos_right m (by positivity)
  rw [sub_mul,q,w]
  have v : (s:ℝ)+1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt lt
  linarith

theorem cell_at (h : 0 < k) (i : UnitPt x) : Cell k x (leftNode k x) (rightNode k x) := by
  have kp : (0:ℝ) < k := by exact_mod_cast h
  have m : (leftIndex k x:ℝ) ≤ x*k ∧
      x*k ≤ (leftIndex k x:ℝ)+1 ∧ (leftIndex k x:ℝ)+1 ≤ k := by
    unfold leftIndex
    split
    · rename_i g
      have a := mul_nonneg i.1 kp.le
      have j : ⌊x*k⌋₊ < k := (Nat.floor_lt a).mpr (by nlinarith)
      exact ⟨Nat.floor_le a,(Nat.lt_floor_add_one _).le,by exact_mod_cast Nat.succ_le_of_lt j⟩
    rename_i g
    rw [le_antisymm i.2 (le_of_not_gt g),Nat.cast_sub h,Nat.cast_one]
    constructor
    · linarith
    exact ⟨by linarith,by linarith⟩
  have a : leftNode k x ≤ x := (div_le_iff₀ kp).mpr m.1
  have b : x ≤ rightNode k x := (le_div_iff₀ kp).mpr m.2.1
  have c : rightNode k x ≤ 1 := (div_le_iff₀ kp).mpr (by simpa only [one_mul] using m.2.2)
  refine ⟨⟨⟨by unfold leftNode; positivity,a.trans i.2⟩,leftIndex k x,div_mul_cancel₀ _ kp.ne'⟩,
    ⟨⟨i.1.trans b,c⟩,leftIndex k x+1,?_⟩,a,b,?_⟩
  · rw [rightNode,div_mul_cancel₀ _ kp.ne',Nat.cast_add_one]
  rw [rightNode,leftNode,sub_mul,div_mul_cancel₀ _ kp.ne',div_mul_cancel₀ _ kp.ne']
  ring

theorem Cell.length (c : Cell k x l r) : l < r := by
  by_contra! g
  have a := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) (Nat.cast_nonneg (α:=ℝ) k)
  linarith [c.len]

theorem Cell.outside (c : Cell k x l r) (h : 0 < k) (i : Node k z) : z ≤ l ∨ r ≤ z := by
  by_contra! m
  linarith only [c.left.gap h i m.1,i.gap h c.right m.2,c.len]

theorem blend_eq (h : 0 < k) (i : UnitPt x) (f : ℝ → ℝ) :
    (rightNode k x-leftNode k x)*blend k f x =
      (rightNode k x-x)*f (leftNode k x)+(x-leftNode k x)*f (rightNode k x) := by
  rw [blend,← mul_assoc,(cell_at h i).len,one_mul]

theorem blend_mono (h : 0 < k) (i : UnitPt x)
    (m : ∀ ⦃z⦄, Node k z → f z ≤ g z) : blend k f x ≤ blend k g x := by
  have c := cell_at h i
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (m c.left) (sub_nonneg.mpr c.hi))
      (mul_le_mul_of_nonneg_left (m c.right) (sub_nonneg.mpr c.lo))) (by positivity)

theorem blend_line (h : 0 < k) (i : UnitPt x) (p b : ℝ) :
    blend k (fun t => p*t+b) x = p*x+b := by
  have c := cell_at h i
  apply mul_left_cancel₀ (sub_pos.mpr c.length).ne'
  rw [blend_eq h i]
  ring

theorem blend_under (h : 0 < k) (i : UnitPt x) (b : Bends 0 1 f) : blend k f x ≤ f x := by
  have c := cell_at h i
  apply le_of_mul_le_mul_left _ (sub_pos.mpr c.length)
  rw [blend_eq h i]
  exact b c.left.1.1 c.lo c.hi c.right.1.2

theorem blend_offset (h : 0 < k) (i : UnitPt x) (f : ℝ → ℝ) (b : ℝ) :
    blend k (fun t => f t+b) x = blend k f x+b := by
  have c := cell_at h i
  apply mul_left_cancel₀ (sub_pos.mpr c.length).ne'
  rw [mul_add _ (blend k f x) b,blend_eq h i,blend_eq h i]
  ring

theorem GridBend.support (q : GridBend k f) (h : 0 < k) (i : UnitPt x) :
    ∃ p b : ℝ, blend k f x = p*x+b ∧ ∀ ⦃t⦄, UnitPt t → blend k f t ≤ p*t+b := by
  have c := cell_at h i
  let l := leftNode k x
  let r := rightNode k x
  let p := (f r-f l)/(r-l)
  let b := f l-p*l
  have lr : 0 < r-l := sub_pos.mpr c.length
  have m : p*l+b = f l := by unfold b; ring
  have n : p*r+b = f r := by unfold b; linarith only [div_mul_cancel₀ (f r-f l) lr.ne']
  refine ⟨p,b,?_,?_⟩
  · rw [← blend_line h i p b]
    unfold blend
    dsimp only
    rw [m,n]
  intro t j
  rw [← blend_line h j p b]
  apply blend_mono h j
  intro z hz
  rcases c.outside h hz with a|a
  · rcases a.eq_or_lt with e|e
    · rw [e,m]
    have w := q hz c.left c.right e c.length
    change Chord f z l r at w
    unfold Chord at w
    rw [← m,← n] at w
    apply le_of_mul_le_mul_left _ lr
    linarith only [w]
  rcases a.eq_or_lt with e|e
  · rw [← e,n]
  have w := q c.left c.right hz c.length e
  change Chord f l r z at w
  unfold Chord at w
  rw [← m,← n] at w
  apply le_of_mul_le_mul_left _ lr
  linarith only [w]

theorem GridBend.interp (q : GridBend k f) (h : 0 < k) : Bends 0 1 (blend k f) := by
  intro s t u i j a g
  obtain ⟨p,b,e,m⟩ := q.support h ⟨i.trans j,a.trans g⟩
  unfold Chord
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (m ⟨i,j.trans (a.trans g)⟩) (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left (m ⟨(i.trans j).trans a,g⟩) (sub_nonneg.mpr j)]

end CommonBounds
