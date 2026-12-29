module

public import CommonBounds.Bilinear

/-! # Paying for approximate chords just once in a block of cycles -/

@[expose] public section
noncomputable section
namespace CommonBounds

def stageSum (F : Sheet) (m : ℕ) : ℕ → Sheet
  | 0 => fun _ _ => 0
  | j+1 => fun x y => stageSum F m j x y+cycleSequence F (m+j) x y

def windowMean (F : Sheet) (m n : ℕ) : Sheet := fun x y => stageSum F m n x y/n
def repairWeight (x : ℝ) := x*(1-x)
def withRepair (k : ℕ) (F : Sheet) (v : ℝ) : Sheet :=
  fun x y => F x y+v*(k:ℝ)^2*repairWeight x
def Debt (f : ℝ → ℝ) (v : ℝ) :=
  ∀ ⦃x y z⦄, 0 ≤ x → x ≤ y → y ≤ z → z ≤ 1 →
    (z-y)*f x+(y-x)*f z ≤ (z-x)*(f y+v)
def StageError (F : Sheet) (m : ℕ) (e : ℝ) := Under (alternatingLimit F) (addOffset (cycleSequence F m) e)

variable {F : Sheet} {m n k : ℕ} {x y z u v e : ℝ}

theorem Copula.monotone_stage (c : Copula F) (a : m ≤ n) :
    Under (cycleSequence F m) (cycleSequence F n) := by
  intro s t i j
  exact (monotone_nat_of_le_succ (f:=fun r => cycleSequence F r s t)
    (fun r => (c.sandwich r i j).1.trans (c.sandwich r i j).2)) a

theorem Copula.stage_hull (c : Copula F) (n : ℕ) : Under (cycleSequence F n) (alternatingLimit F) := by
  intro s t i j
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (c.converges i j)
    ((Filter.eventually_ge_atTop n).mono fun _ a => c.monotone_stage a i j)

theorem Copula.span (c : Copula F) (m n : ℕ) (i : UnitPt x) (j : UnitPt y) :
    (n:ℝ)*F x y ≤ stageSum F m n x y ∧
    stageSum F m n x y ≤ (n:ℝ)*cycleSequence F (m+(n-1)) x y := by
  induction n with
  | zero => simp [stageSum]
  | succ n d =>
    rw [stageSum,Nat.add_sub_cancel,Nat.cast_add_one]
    have lo : F x y ≤ cycleSequence F (m+n) x y :=
      c.monotone_stage (Nat.zero_le (m+n)) i j
    have hi := c.monotone_stage (Nat.add_le_add_left (Nat.sub_le n 1) m) i j
    constructor
    · linarith only [d.1,lo]
    linarith only [d.2,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n)]

theorem Copula.mean_bounds (c : Copula F) (m : ℕ) (p : 0 < n) (i : UnitPt x) (j : UnitPt y) :
    F x y ≤ windowMean F m n x y ∧ windowMean F m n x y ≤ cycleSequence F (m+(n-1)) x y := by
  have a := c.span m n i j
  exact ⟨(le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith only [a.1]),
    (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith only [a.2])⟩

theorem Copula.one_move (c : Copula F) (j : UnitPt u)
    (i : 0 ≤ x) (l : x ≤ y) (a : y ≤ z) (g : z ≤ 1) :
    (z-y)*F x u + (y-x)*F z u ≤ (z-x)*fullCycle F y u := by
  have e : UnitPt x := ⟨i,l.trans (a.trans g)⟩
  have r : UnitPt z := ⟨(i.trans l).trans a,g⟩
  have w : liftRows F y u ≤ fullCycle F y u := c.lift.flip.to_lift j ⟨i.trans l,a.trans g⟩
  have q := c.lift_bend j i l a g
  unfold Chord at q
  linarith only [q,mul_le_mul_of_nonneg_left (c.to_lift e j) (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left (c.to_lift r j) (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left w (sub_nonneg.mpr (l.trans a))]

theorem Copula.total_moves (c : Copula F) (m n : ℕ) (j : UnitPt u)
    (i : 0 ≤ x) (l : x ≤ y) (a : y ≤ z) (g : z ≤ 1) :
    (z-y)*stageSum F m n x u + (y-x)*stageSum F m n z u ≤
    (z-x)*(stageSum F m n y u+cycleSequence F (m+n) y u-cycleSequence F m y u) := by
  induction n with
  | zero => simp [stageSum]
  | succ n b =>
    have w := (c.stages (m+n)).one_move j i l a g
    rw [← show cycleSequence F (m+n+1) = fullCycle (cycleSequence F (m+n)) from rfl] at w
    rw [stageSum,Nat.add_succ]
    linarith only [w,b]

theorem Copula.allowance (c : Copula F) (r : StageError F m e)
    (p : 0 < n) (j : UnitPt u) : Debt (fun t => windowMean F m n t u) (e/n) := by
  intro x y z i l a g
  have b := c.total_moves m n j i l a g
  have step : cycleSequence F (m+n) y u ≤ cycleSequence F m y u+e :=
    (c.stage_hull (m+n) ⟨i.trans l,a.trans g⟩ j).trans (r ⟨i.trans l,a.trans g⟩ j)
  have q := mul_le_mul_of_nonneg_left step (sub_nonneg.mpr (l.trans a))
  unfold windowMean
  field_simp
  linarith only [b,q]

theorem debt_grid {f : ℝ → ℝ} (h : 0 < k) (g : Debt f v) (b : 0 ≤ v) :
    GridBend k (fun x => f x+v*(k:ℝ)^2*repairWeight x) := by
  intro x y z i j q l a
  have w := g i.1.1 l.le a.le q.1.2
  have p := one_le_mul_of_one_le_of_one_le (i.gap h j l) (j.gap h q a)
  have t := mul_le_mul_of_nonneg_left p (mul_nonneg b (sub_nonneg.mpr (l.trans a).le))
  unfold Chord repairWeight
  linarith only [w,t]

theorem Copula.vertical (c : Copula F) (q : 0 < m) (i : UnitPt x) :
    Bends 0 1 (cycleSequence F m x) := by
  cases m with
  | zero => omega
  | succ t => exact (c.stages t).lift.flip.lift_bend i

theorem Copula.mean_bend (c : Copula F) (q : 0 < m) (p : 0 < n)
    (i : UnitPt x) : Bends 0 1 (windowMean F m n x) := by
  have w : ∀ s, Bends 0 1 (stageSum F m s x) := by
    intro s
    induction s with
    | zero => intro a b d _ _ _ _; simp [stageSum,Chord]
    | succ s f =>
      intro a b d j l u g
      have t := f j l u g
      have r := c.vertical (show 0 < m+s by omega) i j l u g
      unfold Chord at *
      rw [stageSum]
      linarith only [t,r]
  intro a b d j l u g
  have v := w n j l u g
  unfold Chord windowMean at *
  field_simp
  exact v

def rowExtension (k : ℕ) (F : Sheet) : Sheet :=
  fun x y => blend k (fun t => F t y) x

theorem Copula.repaired (c : Copula F) (r : StageError F m e) (b : 0 ≤ e)
    (h : 0 < k) (q : 0 < m) (p : 0 < n) :
    Separate 0 1 (rowExtension k (withRepair k (windowMean F m n) (e/n))) := by
  constructor
  · intro t l g
    exact (debt_grid h (c.allowance r p ⟨l,g⟩) (by positivity)).interp h
  intro t l g x y z i j a w
  have cell := cell_at h ⟨l,g⟩
  have u (s : ℝ) (v : UnitPt s) :=
    (c.mean_bend q p v).offset (e/n*(k:ℝ)^2*repairWeight s) i j a w
  have left := u _ cell.left.1
  have right := u _ cell.right.1
  have lo := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr cell.lo)
  have hi := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr cell.hi)
  unfold Chord at *
  unfold rowExtension blend withRepair
  linarith only [mul_le_mul_of_nonneg_left left hi, mul_le_mul_of_nonneg_left right lo]

theorem bowl_limits (i : UnitPt x) : 0 ≤ repairWeight x ∧ repairWeight x ≤ 1/4 :=
  ⟨mul_nonneg i.1 (sub_nonneg.mpr i.2), by unfold repairWeight; nlinarith [sq_nonneg (x-1/2)]⟩

theorem Copula.block_rate (c : Copula F) (r : StageError F m e) (b : 0 ≤ e)
    (h : 0 < k) (q : 0 < m) (p : 0 < n) :
    StageError F (m+n) (1/(4*k)+(k:ℝ)^2*e/(4*n)) := by
  let A := withRepair k (windowMean F m n) (e/n)
  let v := (k:ℝ)^2*e/(4*n)
  have b0 : 0 ≤ e/n*(k:ℝ)^2 := by positivity
  have base : Under F A := by
    intro t w i j
    exact (c.mean_bounds m p i j).1.trans
      (le_add_of_nonneg_right (mul_nonneg b0 (bowl_limits i).1))
  have cap : Under A (addOffset (cycleSequence F (m+(n-1))) v) := by
    intro t w i j
    apply add_le_add (c.mean_bounds m p i j).2
    exact (mul_le_mul_of_nonneg_left (bowl_limits i).2 b0).trans_eq (by unfold v;ring)
  have a : Under F (addOffset (rowExtension k A) (1/(4*k))) := by
    intro t w i j
    exact (c.row_gap h i j).trans (add_le_add_left
      (blend_mono h i (fun _ l => base l.1 j)) _)
  have t := c.hull_under a (both_offset (c.repaired r b h q p) _)
  intro x y i j
  have d := c.stages (m+(n-1))
  have s : rowExtension k A x y ≤ fullCycle (cycleSequence F (m+(n-1))) x y+v := by
    apply le_trans (blend_mono h i (fun _ z => cap z.1 j))
    unfold addOffset
    rw [blend_offset h i]
    apply add_le_add_left
    exact (blend_mono h i (fun _ u => d.to_lift u.1 j)).trans
      ((blend_under h i (d.lift_bend j)).trans (d.lift.flip.to_lift j i))
  rw [← show cycleSequence F (m+(n-1)+1) = fullCycle (cycleSequence F (m+(n-1))) from rfl,
    Nat.add_assoc,Nat.sub_add_cancel p] at s
  have u := t i j
  unfold addOffset at u ⊢
  unfold v at s
  linarith only [u,s]

end CommonBounds
