import SplitArithmetic.Rectangle

/-! An independent minimum algorithm for integral positive forms.
One centering shear per pass and at most A passes. -/
namespace SplitArithmetic.Reduction

structure Triple where
  A : ℤ
  B : ℤ
  C : ℤ

def val (q : Triple) (x y : ℤ) := q.A*x^2 + q.B*x*y + q.C*y^2
def shift (q : Triple) := (q.B+q.A)/(2*q.A)
def center (q : Triple) : Triple :=
  ⟨q.A, q.B-2*shift q*q.A, q.C - shift q*q.B + (shift q)^2*q.A⟩
def swap (q : Triple) : Triple := ⟨q.C,q.B,q.A⟩

def positive (q : Triple) := ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < val q x y

def least (q : Triple) (n : ℤ) :=
  (∀ x y, x ≠ 0 ∨ y ≠ 0 → n ≤ val q x y) ∧
  ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ val q x y = n

def descend : ℕ → Triple → ℤ
  | 0, q => q.A
  | h+1, q => if (center q).C < q.A then descend h (swap (center q)) else q.A

theorem shear (q : Triple) (x y : ℤ) :
    val (center q) x y = val q (x-shift q*y) y := by
  unfold val center
  ring

theorem exchange (q : Triple) (x y : ℤ) : val (swap q) x y = val q y x := by
  unfold val swap
  ring

theorem small {q : Triple} (a : 0 < q.A) : |(center q).B| ≤ q.A := by
  have h := Int.emod_nonneg (q.B+q.A) (show 2*q.A ≠ 0 by omega)
  have l := Int.emod_lt_of_pos (q.B+q.A) (show 0 < 2*q.A by omega)
  have t : (center q).B = (q.B+q.A)%(2*q.A) - q.A := by
    change q.B - 2*shift q*q.A = _
    unfold shift
    rw [Int.emod_def]
    ring
  rw [t,abs_le]
  omega

theorem short {q : Triple} (a : 0 < q.A) (h : |q.B| ≤ q.A) (l : q.A ≤ q.C) :
    least q q.A := by
  refine ⟨?_,1,0,.inl one_ne_zero,by simp [val]⟩
  intro x y e
  have w : 0 < x^2 - |x*y| + y^2 := by
    rcases e with u|u <;> rcases le_total 0 (x*y) with v|v
    all_goals
      first | rw [abs_of_nonneg v] | rw [abs_of_nonpos v]
      nlinarith [sq_pos_of_ne_zero u,sq_nonneg (x+y),sq_nonneg (x-y)]
  have b : -(q.B*x*y) ≤ q.A * |x*y| := by
    rw [mul_assoc]
    exact (neg_le_abs _).trans ((abs_mul q.B (x*y)).le.trans
      (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  have g := mul_le_mul_of_nonneg_left (show 1 ≤ x^2 - |x*y| + y^2 from w) a.le
  unfold val
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg y)]

theorem move (q : Triple) (x y : ℤ) (n : x ≠ 0 ∨ y ≠ 0) : x - shift q*y ≠ 0 ∨ y ≠ 0 := by
  by_cases e : y = 0
  · simpa [e] using n
  exact .inr e

theorem uncenter (q : Triple) {z : ℤ} (h : least (center q) z) : least q z := by
  constructor
  · intro x y e
    have v : x + shift q*y ≠ 0 ∨ y ≠ 0 := by
      contrapose! e; simpa [e.2] using e
    simpa [shear] using h.1 _ _ v
  obtain ⟨x,y,n,g⟩ := h.2
  exact ⟨_,_,move q x y n,(shear _ _ _).symm.trans g⟩

theorem unswap (q : Triple) {z : ℤ} (h : least (swap q) z) : least q z := by
  refine ⟨fun x y e => by rw [← exchange];exact h.1 _ _ e.symm,?_⟩
  obtain ⟨x,y,n,g⟩ := h.2
  exact ⟨y,x,n.symm,(exchange _ _ _).symm.trans g⟩

theorem minimum (q : Triple) (h : positive q) (n : ℕ) (b : q.A ≤ n) :
    least q (descend n q) := by
  induction n generalizing q with
  | zero =>
    have a : 0 < q.A := by simpa [val] using h 1 0 (.inl one_ne_zero)
    omega
  | succ n ih =>
    have a : 0 < q.A := by simpa [val] using h 1 0 (.inl one_ne_zero)
    apply uncenter
    rw [descend]
    split
    next s =>
      apply unswap
      apply ih
      · intro x y v
        rw [exchange,shear]
        exact h _ _ (move _ _ _ v.symm)
      · change (center q).C ≤ _
        omega
    next s => exact short (q:=center q) a (small a) (le_of_not_gt s)

def dataOf (T : Op) : Triple := ⟨T.c,T.d-T.a,-T.b⟩

theorem as_area (T : Op) (x y : ℤ) : val (dataOf T) x y = form T (x,y) := by
  simp [val,dataOf,area_formula,sub_eq_add_neg]

theorem pos_area {T : Op} (hc : 0 < T.c) (g : 0 < delta T)
    {v : Plane} (z : v ≠ 0) : 0 < form T v := by
  have u := along_second T v
  have k : 0 ≤ 4*T.c*form T v := u.symm ▸
    add_nonneg (sq_nonneg _) (mul_nonneg g.le (sq_nonneg _))
  have b : 0 ≤ form T v := nonneg_of_mul_nonneg_right k (by positivity)
  exact lt_of_le_of_ne b (abs_pos.mp (definite g z)).symm

theorem reduction_minimum {T : Op} (hc : 0 < T.c) (g : 0 < delta T) :
    least (dataOf T) (descend T.c.toNat (dataOf T)) := by
  refine minimum _ ?_ _ (by change T.c ≤ _;omega)
  intro x y e
  rw [as_area]
  apply pos_area hc g
  simp only [ne_eq,Prod.mk_eq_zero]
  tauto

end SplitArithmetic.Reduction
