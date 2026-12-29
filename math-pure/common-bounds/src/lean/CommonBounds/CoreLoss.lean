module

public import CommonBounds.StripLoss

/-! # How the two directions amplify an observation error -/

@[expose] public section
noncomputable section
namespace CommonBounds

def Inside (x : ℝ) : Prop := 3/8 < x ∧ x < 5/8
def chordFactor (x : ℝ) := (1/4)/min (x-3/8) (5/8-x)

variable {B : Sheet} {u v x y h c : ℝ}

theorem Inside.in_core (i : Inside x) : InCore x := ⟨i.1.le,i.2.le⟩
theorem Inside.mirror (i : Inside x) : Inside (1-x) :=
  ⟨by linarith only [i.2],by linarith only [i.1]⟩

theorem Inside.weight (i : Inside x) : 0 < min (x-3/8) (5/8-x) :=
  lt_min (sub_pos.mpr i.1) (sub_pos.mpr i.2)

theorem Inside.factor (i : Inside x) : 0 < chordFactor x := div_pos (by norm_num) i.weight

theorem SquareCover.one_chord (k : SquareCover B) (i : InCore x) (j : Inside y) (u : InCore v) :
    excess B x v ≤ chordFactor y * excess B x y := by
  have z := k.excess_nonneg i.unit u.unit
  have w := k.excess_nonneg i.unit j.in_core.unit
  unfold chordFactor
  rw [div_mul_eq_mul_div,le_div_iff₀ j.weight]
  have p := k.core_rows i
  rcases le_total v y with e|e
  · have t := p u.1 e j.2.le le_rfl
    unfold Chord at t
    have q := mul_nonneg (sub_nonneg.mpr e) (k.excess_nonneg i.unit
      (y := 5/8) (by constructor <;> norm_num))
    linarith only [t,q,mul_le_mul_of_nonneg_left (min_le_right (y-3/8) (5/8-y)) z,
      mul_le_mul_of_nonneg_right u.1 w]
  have t := p le_rfl j.1.le e u.2
  unfold Chord at t
  have q := mul_nonneg (sub_nonneg.mpr e) (k.excess_nonneg i.unit
    (y := 3/8) (by constructor <;> norm_num))
  linarith only [t,q,mul_le_mul_of_nonneg_left (min_le_left (y-3/8) (5/8-y)) z,
    mul_le_mul_of_nonneg_right u.2 w]

theorem SquareCover.two_chords (k : SquareCover B) (i : Inside x) (j : Inside y) :
    CoreBudget B (chordFactor x*chordFactor y*excess B x y) := by
  intro u v a b
  have e := k.flip.one_chord b i a
  rw [excess_flip,excess_flip] at e
  rw [mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (k.one_chord i.in_core j b) i.factor.le)

theorem SquareCover.interior_loss (k : SquareCover B) (i : Inside x) (j : Inside y)
    (l : 0 < h) (r : h ≤ 1) (z : excess B x y ≤ h^3) :
    WholeBudget B (stripFactor (chordFactor x*chordFactor y)*h^2) := by
  have p := mul_pos i.factor j.factor
  apply k.from_core l r p.le
  intro u v a b
  exact (k.two_chords i j a b).trans (mul_le_mul_of_nonneg_left z p.le)

theorem SquareCover.middle_loss (k : SquareCover B) (l : 0 < h) (r : h ≤ 1)
    (cp : 0 ≤ c) (w : excess B (3/8) (1/2) ≤ c*h^6) :
    WholeBudget B (stripFactor (2*edgeFactor c)*h^2) := by
  have m : Inside (1/2) := by constructor <;> norm_num
  have v : 0 ≤ edgeFactor c := by unfold edgeFactor; positivity
  apply k.from_core l r (mul_nonneg (by norm_num) v)
  intro x y i j
  have q := k.one_chord i m j
  rw [show chordFactor (1/2) = 2 by norm_num [chordFactor]] at q
  have z : excess B (3/8) (1/2) ≤ c*(h^3)^2 := by rw [← pow_mul]; exact w
  rw [mul_assoc]
  exact q.trans (mul_le_mul_of_nonneg_left (k.edge_line (pow_pos l _) (pow_le_one₀ l.le r) z i)
    (by norm_num))

theorem SquareCover.edge_loss (k : SquareCover B) (j : Inside y)
    (l : 0 < h) (r : h ≤ 1) (w : excess B (3/8) y ≤ h^6) :
    WholeBudget B (stripFactor (2*edgeFactor (chordFactor y))*h^2) := by
  apply k.middle_loss l r j.factor.le
  have a : InCore (3/8) := by constructor <;> norm_num
  have b : InCore (1/2) := by constructor <;> norm_num
  exact (k.one_chord a j b).trans (mul_le_mul_of_nonneg_left w j.factor.le)

theorem SquareCover.vertex_loss (k : SquareCover B)
    (l : 0 < h) (r : h ≤ 1) (w : excess B (3/8) (3/8) ≤ h^9) :
    WholeBudget B (stripFactor (2*edgeFactor (stripFactor 1))*h^2) := by
  apply k.middle_loss l r (by norm_num [stripFactor])
  have a : UnitPt (3/8) := by constructor <;> norm_num
  have b : UnitPt (1/2) := by constructor <;> norm_num
  have z : excess B (3/8) (3/8) ≤ 1*(h^3)^3 := by rw [one_mul,← pow_mul]; exact w
  have q := k.strip_loss (pow_pos l 3) (pow_le_one₀ l.le r) (by norm_num : (0:ℝ) ≤ 1)
    z a b (min_le_left _ _)
  rw [← pow_mul] at q
  exact q

end CommonBounds
