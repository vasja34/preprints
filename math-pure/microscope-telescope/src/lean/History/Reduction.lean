module

public import History.Geometry

@[expose] public section

/-! Recover the residue comparisons using only monotonicity and rank
preservation of reduction. No assumption that reduction preserves meets. -/
namespace History
noncomputable section
open Row
variable {R E : Type*} [Lattice R] [OrderTop R] [Lattice E] [OrderTop E]
variable {v : Measure R} {d : Measure E} {p : ℝ}

structure Reduction (v : Measure R) (d : Measure E) where
  toField : R → E
  increasing : Monotone toField
  preserve : ∀ s, d.d (toField s) = v.d s

theorem reduced_lower (red : Reduction v d) (s t : R) :
    v.d (s ⊓ t) ≤ d.d (red.toField s ⊓ red.toField t) := by
  rw [← red.preserve]
  exact d.mono (le_inf (red.increasing inf_le_left) (red.increasing inf_le_right))

/-- The products are rational. A complement in the transported chart
has only a rank-zero intersection with the original sign after reduction. -/
structure ProductTest (red : Reduction v d) (s t : R) where
  back : R
  overlap : d.d (red.toField t ⊓ red.toField back) = 0
  plus : v.d (s ⊓ t) = v.d s * v.d t
  minus : v.d (s ⊓ back) = v.d s * (1 - v.d t)

theorem reduced_product (red : Reduction v d) {s t : R} (T : ProductTest red s t) :
    d.d (red.toField s ⊓ red.toField t) = v.d s * v.d t := by
  exact split_exact d _ _ _ _ (v.d s * (1-v.d t)) T.overlap
    (by rw [red.preserve]; ring)
    (T.plus.symm.trans_le (reduced_lower red s t))
    (T.minus.symm.trans_le (reduced_lower red s T.back))

/-- Only these four pairs use the disjoint-product argument. The other
two reference meets use the backward path and the fixed shears. -/
structure Chart (red : Reduction v d) (p : ℝ) where
  u : Row → R
  single : ∀ r, v.d (u r) = if r = ref then 1/2 else p
  refX : d.d (red.toField (u ref) ⊓ red.toField (u x)) = 0
  refZ : d.d (red.toField (u ref) ⊓ red.toField (u z)) = 0
  refY : ProductTest red (u ref) (u y)
  xy : ProductTest red (u x) (u y)
  xz : ProductTest red (u x) (u z)
  yz : ProductTest red (u y) (u z)

variable {red : Reduction v d}
def calibrated (T : Chart red p) : Cuts d p where
  u r := red.toField (T.u r)
  single r := (red.preserve _).trans (T.single r)
  rx := T.refX
  rz := T.refZ
  ry := by rw [reduced_product red T.refY, T.single, T.single]; norm_num; ring
  xy := by rw [reduced_product red T.xy, T.single, T.single]; norm_num; ring
  xz := by rw [reduced_product red T.xz, T.single, T.single]; norm_num; ring
  yz := by rw [reduced_product red T.yz, T.single, T.single]; norm_num; ring

theorem reduced_three (red : Reduction v d) (s t w : R) :
    v.d ((s ⊓ t) ⊓ w) ≤ d.d ((red.toField s ⊓ red.toField t) ⊓ red.toField w) := by
  apply (reduced_lower red (s ⊓ t) w).trans
  exact d.mono (inf_le_inf_right _ (le_inf (red.increasing inf_le_left)
    (red.increasing inf_le_right)))

def split_from_chart (T : Chart red p)
    (test : ProductTest red (T.u y ⊓ T.u z) (T.u x)) : Split (calibrated T) where
  other := red.toField test.back
  opp := test.overlap
  plus := by
    apply le_trans _ (reduced_three red (T.u y) (T.u z) (T.u x))
    rw [test.plus, T.yz.plus, T.single, T.single, T.single]
    norm_num [pow_two]
  minus := by
    apply le_trans _ (reduced_three red (T.u y) (T.u z) test.back)
    rw [test.minus, T.yz.plus, T.single, T.single, T.single]
    norm_num [pow_two]

theorem disjoint_triple (T : Chart red p)
    (test : ProductTest red (T.u y ⊓ T.u z) (T.u x)) :
    triple (calibrated T) = p^3 := independent _ (split_from_chart T test)

/-- Even at the centre, the extra sign needed in the independent
chart cannot equal the anchored reference. -/
theorem other_ne_ref (C : Cuts d (1/2)) (sp : Split C) :
    sp.other ≠ C.u ref := by
  intro eq
  have a := sp.minus
  rw [eq] at a
  have b := d.mono (show (C.u y ⊓ C.u z) ⊓ C.u ref ≤ C.u ref ⊓ C.u z from
    le_inf inf_le_right (inf_le_left.trans inf_le_right))
  linarith [C.rz]

end
end History
