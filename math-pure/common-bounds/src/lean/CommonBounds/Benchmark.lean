module

public import CommonBounds.Central
public import CommonBounds.ZeroResponse
public import CommonBounds.Prices

/-! # The product benchmark has a linear bound from any interior observation -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {B : Sheet} {x y u v : ℝ}

theorem Shaped.row_product (k : Shaped B) (i : UnitPt x) (j : UnitPt y) (d : UnitPt v) :
    min y (1-y)*(B x v-x*v) ≤ B x y-x*y := by
  have z := sub_nonneg.mpr (k.above_product i d)
  have w := sub_nonneg.mpr (k.above_product i j)
  rcases le_total v y with e|e
  · have p := k.bend.2 i.1 i.2 d.1 e j.2 le_rfl
    unfold Chord at p
    rw [k.oneRight i] at p
    linarith only [p,mul_le_mul_of_nonneg_right (min_le_right y (1-y)) z,mul_nonneg d.1 w]
  have p := k.bend.2 i.1 i.2 le_rfl j.1 e d.2
  unfold Chord at p
  rw [k.zeroRight i] at p
  linarith only [p,mul_le_mul_of_nonneg_right (min_le_left y (1-y)) z,mul_nonneg (sub_nonneg.mpr d.2) w]

theorem Shaped.product_control (k : Shaped B) (i : UnitPt x) (j : UnitPt y)
    (l : UnitPt u) (r : UnitPt v) : min x (1-x)*min y (1-y)*(B u v-u*v) ≤ B x y-x*y := by
  have w := k.flip.row_product r i l
  unfold transposeSheet at w
  rw [mul_comm v u,mul_comm v x] at w
  rw [mul_comm (min x _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left w (le_min j.1 (sub_nonneg.mpr j.2))).trans (k.row_product i j r)

theorem Shaped.product_one (k : Shaped B) (a : 0 < x) (b : x < 1) (p : 0 < y) (q : y < 1)
    (e : B x y = x*y) : Agrees B independence := by
  intro u v l r
  have w := k.product_control ⟨a.le,b.le⟩ ⟨p.le,q.le⟩ l r
  rw [e,sub_self] at w
  apply le_antisymm _ (k.above_product l r)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right w
    (mul_pos (lt_min a (sub_pos.mpr b)) (lt_min p (sub_pos.mpr q))))

end CommonBounds
