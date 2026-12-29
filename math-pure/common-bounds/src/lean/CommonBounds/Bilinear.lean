module

public import CommonBounds.Mesh

/-! # Two applications of the same interpolation rule -/

@[expose] public section
noncomputable section
namespace CommonBounds

def addOffset (F : Sheet) (d : ℝ) : Sheet := fun x y => F x y+d
def GridUnder (k : ℕ) (F G : Sheet) : Prop :=
  ∀ ⦃x y⦄, Node k x → Node k y → F x y ≤ G x y
def GridRows (k : ℕ) (F : Sheet) : Prop :=
  ∀ ⦃y⦄, Node k y → GridBend k (fun x => F x y)

variable {k : ℕ} {x y d : ℝ} {F G : Sheet} {f : ℝ → ℝ}

theorem Bends.offset (s : Bends 0 1 f) (d : ℝ) : Bends 0 1 (fun x => f x+d) := by
  intro a b c i j l r
  have v := s i j l r
  unfold Chord at *
  linarith only [v]

theorem both_offset (s : Separate 0 1 F) (d : ℝ) : Separate 0 1 (addOffset F d) :=
  ⟨fun _ l r => (s.1 l r).offset d,fun _ l r => (s.2 l r).offset d⟩

theorem bilin_flip (k : ℕ) (F : Sheet) (x y : ℝ) :
    bilinear k (transposeSheet F) x y = bilinear k F y x := by
  simp only [bilinear,blend,transposeSheet]
  ring

theorem bilin_offset (h : 0 < k) (i : UnitPt x) (j : UnitPt y) (F : Sheet) (d : ℝ) :
    bilinear k (addOffset F d) x y = bilinear k F x y+d := by
  have v : (fun u => blend k (fun t => addOffset F d t u) x) =
      fun u => blend k (fun t => F t u) x+d := funext fun u =>
    blend_offset h i (fun t => F t u) d
  rw [bilinear,v,blend_offset h j,bilinear]

theorem GridUnder.interp (q : GridUnder k F G) (h : 0 < k) :
    Under (bilinear k F) (bilinear k G) :=
  fun _ _ i j => blend_mono h j (fun _ e => blend_mono h i (fun _ r => q r e))

theorem bilin_under (h : 0 < k) (g : Separate 0 1 G) : Under (bilinear k G) G := by
  intro x y i j
  apply le_trans _ (blend_under h j (g.2 i.1 i.2))
  exact blend_mono h j (fun _ t => blend_under h i (g.1 t.1.1 t.1.2))

theorem GridRows.interp (q : GridRows k F) (h : 0 < k) (j : UnitPt y) :
    Bends 0 1 (fun t => bilinear k F t y) := by
  intro a b c i m l r
  have v := cell_at h j
  have left := (q v.left).interp h i m l r
  have right := (q v.right).interp h i m l r
  have lo := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr v.lo)
  have hi := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr v.hi)
  unfold Chord at *
  unfold bilinear
  unfold blend at *
  linarith only [mul_le_mul_of_nonneg_left left hi, mul_le_mul_of_nonneg_left right lo]

theorem grid_separate (h : 0 < k) (r : GridRows k F) (s : GridRows k (transposeSheet F)) :
    Separate 0 1 (bilinear k F) := by
  refine ⟨fun _ i j => r.interp h ⟨i,j⟩,?_⟩
  intro u i j
  rw [show bilinear k F u = fun t => bilinear k (transposeSheet F) t u from
    funext fun t => (bilin_flip k F t u).symm]
  exact s.interp h ⟨i,j⟩

theorem Copula.cover_bilin (c : Copula F) (h : 0 < k) :
    Under (bilinear k F) (fullCycle F) := by
  intro x y i j
  apply le_trans _ (blend_under h j (c.lift.flip.lift_bend i))
  apply blend_mono h j
  intro t e
  apply le_trans _ (c.lift.flip.to_lift e.1 i)
  exact (blend_mono h i (fun _ u => c.to_lift u.1 e.1)).trans (blend_under h i (c.lift_bend e.1))

theorem Copula.row_gap (c : Copula F) (h : 0 < k) (i : UnitPt x) (j : UnitPt y) :
    F x y ≤ blend k (fun t => F t y) x + 1/(4*k) := by
  have a := cell_at h i
  have w := c.lip_x a.left.1.1 a.lo i.2 j
  have b := c.mono_x i.1 a.hi a.right.1.2 j
  have t : (x-leftNode k x)*(rightNode k x-x) ≤ (rightNode k x-leftNode k x)*(1/(4*k)) := by
    have m : 1/(4*(k:ℝ)) = (rightNode k x-leftNode k x)/4 := by
      field_simp
      linarith only [a.len]
    rw [m]
    nlinarith [sq_nonneg (2*x-rightNode k x-leftNode k x)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr a.length)
  rw [mul_add,blend_eq h i]
  linarith only [t,mul_le_mul_of_nonneg_left w (sub_nonneg.mpr a.hi),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr a.lo)]

theorem Copula.sample_gap (c : Copula F) (h : 0 < k) :
    Under F (addOffset (bilinear k F) (1/(2*k))) := by
  intro x y i j
  have u := c.flip.row_gap h j i
  have v := blend_mono (f:=F x) (g:=fun t => blend k (fun z => F z t) x+1/(4*k))
    h j (fun _ e => c.row_gap h i e.1)
  rw [blend_offset h j] at v
  unfold transposeSheet at u
  unfold addOffset bilinear
  rw [show 1/(2*(k:ℝ)) = 1/(4*k)+1/(4*k) by ring]
  exact u.trans (by rw [← add_assoc]; exact add_le_add_left v _)

end CommonBounds
