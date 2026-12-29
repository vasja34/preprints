module

public import CommonBounds.FiniteRow

/-! # Initial measurement error, grid resolution and iteration count -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Real

def Measurement (k : ℕ) (F A : Sheet) (ε : ℝ) :=
  GridUnder k F (addOffset A ε) ∧ GridUnder k A (addOffset F ε)

def gridEstimate (k n : ℕ) (A : Sheet) := bilinear k (rounds k A n)

variable {F G A : Sheet} {k n : ℕ} {d ε : ℝ}

theorem pass_lift (h : 0 < k) (c : Copula F) (q : Under F (addOffset (bilinear k A) d)) :
    Under (liftRows F) (addOffset (bilinear k (rowSweep k A)) d) := by
  apply c.lift_under
  · exact fun _ _ i j => (q i j).trans (add_le_add_left ((sweep_top h A).interp h i j) d)
  exact fun _ j => ((sweep_rows h A).interp h j).offset d

theorem pass_flip (q : Under F (addOffset (bilinear k A) d)) :
    Under (transposeSheet F) (addOffset (bilinear k (transposeSheet A)) d) := by
  intro x y i j
  rw [addOffset,bilin_flip]
  exact q j i

theorem Copula.pass_lower (c : Copula F) (h : 0 < k)
    (q : GridUnder k F (addOffset A ε)) (n : ℕ) :
    Under (cycleSequence F n) (addOffset (gridEstimate k n A) (ε+1/(2*k))) := by
  induction n with
  | zero =>
    intro x y i j
    have v := q.interp h i j
    rw [bilin_offset h i j] at v
    have t := c.sample_gap h i j
    change F x y ≤ bilinear k A x y+(ε+1/(2*k))
    unfold addOffset at t
    linarith only [v,t]
  | succ n r =>
    exact pass_flip (pass_lift h (c.stages n).lift.flip (pass_flip (pass_lift h (c.stages n) r)))

theorem Separate.pass_upper (b : Separate 0 1 G) (q : GridUnder k A G) (n : ℕ) :
    GridUnder k (rounds k A n) G := by
  induction n with
  | zero => exact q
  | succ n r =>
    have i := sweep_under r (fun _ j _ _ _ a _ t u v => b.1 j.1.1 j.1.2 a.1.1 u.le v.le t.1.2)
    have s : GridUnder k (transposeSheet (rowSweep k (rounds k A n))) (transposeSheet G) :=
      fun _ _ l w => i w l
    have a := sweep_under s (fun _ j _ _ _ e _ t u v => b.2 j.1.1 j.1.2 e.1.1 u.le v.le t.1.2)
    exact fun _ _ l w => a w l

theorem sampled_rate (c : Copula F) (h : 0 < k) (p : 0 < n)
    (a : Measurement k F A ε) :
    Under (gridEstimate k n A) (addOffset (alternatingLimit F) ε) ∧
    Under (alternatingLimit F) (addOffset (gridEstimate k n A) (ε+1/(2*k)+3/(4*√n))) := by
  have s := both_offset c.hull_shaped.bend ε
  have u : GridUnder k A (addOffset (alternatingLimit F) ε) :=
    fun _ _ i j => (a.2 i j).trans (add_le_add_left (c.to_hull i.1 j.1) ε)
  constructor
  · intro x y i j
    exact ((s.pass_upper u n).interp h i j).trans (bilin_under h s i j)
  intro x y i j
  have l := c.pass_lower h a.1 n i j
  have t := scale_rate c n p i j
  unfold addOffset at *
  linarith only [l,t]

end CommonBounds
