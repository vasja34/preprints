module

public import CommonBounds.ContactSet

/-! # A product block with one extended side gives a quantitative inverse -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {q r : ℝ → ℝ} {Q z u v x y d g ε : ℝ} {C : Sheet}

theorem block_one_side (c : BelowDiag (inputDiagonal q) C) (i : UnitPt x) (j : UnitPt y)
    (k : UnitPt z) (e : x ≤ z) (s : z-q z ≤ x) (b : z-q z ≤ y) (t : y ≤ z+g)
    (p : 0 < q z+g) :
    (C x y-(z-q z))*(q z+g) ≤ (x-(z-q z))*(y-(z-q z))+g^2/4 := by
  have a := single_cap c i j k
  rw [max_eq_left (sub_nonpos.mpr e)] at a
  rcases le_total y z with l|l
  · rw [max_eq_left (sub_nonpos.mpr l)] at a
    linarith only [mul_nonpos_of_nonpos_of_nonneg
        (show C x y-(z-q z) ≤ 0 by linarith only [a]) p.le,
        mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr b),sq_nonneg g]
  rw [max_eq_right (sub_nonneg.mpr l)] at a
  have h := mul_le_mul_of_nonneg_right (c.1.le_x i j)
    (show 0 ≤ y-(z-q z) by linarith)
  have f := mul_le_mul_of_nonneg_right (show C x y-(z-q z) ≤ y-z by linarith)
    (sub_nonneg.mpr t)
  linarith only [h,f,sq_nonneg (g-2*(y-z))]

theorem block_extra (c : BelowDiag (inputDiagonal q) C) (i : UnitPt x) (j : UnitPt y)
    (k : UnitPt z) (n : 0 < q z) (l : 0 ≤ g) (t : g ≤ q z)
    (a : z-q z ≤ x) (b : x ≤ z+g) (p : z-q z ≤ y) (m : y ≤ z+g) :
    (C x y-(z-q z))*(q z+g) ≤ (x-(z-q z))*(y-(z-q z))+g^2/4 := by
  have pos := add_pos_of_pos_of_nonneg n l
  rcases le_total x z with f|f
  · exact block_one_side c i j k f a p m pos
  rcases le_total y z with h|h
  · rw [mul_comm (x-(z-q z))]
    exact block_one_side c.flip j i k h p a b pos
  have e := single_cap c i j k
  rw [max_eq_right (sub_nonneg.mpr f),max_eq_right (sub_nonneg.mpr h)] at e
  linarith only [mul_le_mul_of_nonneg_right e pos.le,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr m),sq_nonneg g,
    mul_nonneg (sub_nonneg.mpr t) pos.le]

theorem Tent.extended_block (h : Tent q) (k : UnitPt z) (n : 0 < q z)
    (l : 0 ≤ g) (t : g ≤ q z) (i : UnitPt x) (j : UnitPt y) :
    commonBound q x y ≤ blockCopula (z-q z) (z+g) x y + g^2/4/(q z+g) := by
  have a := sub_nonneg.mpr (h.cap k)
  have b : z-q z < z+g := by linarith
  have e : z+g ≤ 1 := by linarith [h.edge k]
  have pos := add_pos_of_pos_of_nonneg n l
  have w : 0 ≤ g^2/4/(q z+g) := by positivity
  refine ((convex_ceiling h).tolerance (fun _ c => c.1) (block_shaped a b e) w).mp ?_ i j
  intro F c u v s r
  by_cases f : z-q z ≤ u ∧ u ≤ z+g ∧ z-q z ≤ v ∧ v ≤ z+g
  · obtain ⟨au,ub,av,vb⟩ := f
    rw [block_in b au ub av vb,show z+g-(z-q z) = q z+g by ring,add_assoc,← add_div,
      ← sub_le_iff_le_add',le_div_iff₀ pos]
    exact block_extra c s r k n l t au ub av vb
  rw [block_out a b e r f]
  exact (le_min (c.1.le_x s r) (c.1.le_y s r)).trans (le_add_of_nonneg_right w)

theorem Tent.contact_gap (h : Tent q) (k : UnitPt z) (p : 0 < d) (w : d ≤ q z)
    (l : 0 ≤ g) (t : g ≤ q z) :
    d*g-g^2/4 ≤ (z-q z+d-commonBound q (z-q z+d) z)*(q z+g) := by
  have a := sub_nonneg.mpr (h.cap k)
  have i : UnitPt (z-q z+d) := ⟨by linarith,by linarith [k.2]⟩
  have n := p.trans_le w
  have e := h.extended_block k n l t i k
  have pos := add_pos_of_pos_of_nonneg n l
  rw [block_in (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show z+g-(z-q z) = q z+g by ring,add_assoc,← add_div,← sub_le_iff_le_add',
    le_div_iff₀ pos] at e
  linarith only [e]

theorem Tent.left_loss (h : Tent q) (k : UnitPt z) (p : 0 < d) (w : d ≤ q z)
    (t : z-q z+d-commonBound q (z-q z+d) z ≤ ε) :
    d^2 ≤ (q z+2*d)*ε := by
  have n := p.trans_le w
  rcases le_total (2*d) (q z) with f|f
  · linarith only [h.contact_gap k p w (by linarith : 0 ≤ 2*d) f,
      mul_le_mul_of_nonneg_right t (show 0 ≤ q z+2*d by linarith)]
  have b : d/2-q z/8 ≤ ε := by
    apply le_of_mul_le_mul_right _ n
    linarith only [h.contact_gap k p w n.le le_rfl,
      mul_le_mul_of_nonneg_right t (show 0 ≤ q z+q z by linarith)]
  linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ q z+2*d by linarith),
    mul_le_mul_of_nonneg_right f n.le]

theorem Tent.endpoint_loss (h : Tent q) (k : UnitPt z) (p : 0 < d) (w : d ≤ q z)
    (t : z-q z+d-commonBound q (z-q z+d) z ≤ ε ∨ z-commonBound q z (z+q z-d) ≤ ε) :
    d^2 ≤ (q z+2*d)*ε := by
  rcases t with u|u
  · exact h.left_loss k p w u
  have eq : reflected q (1-z) = q z := by unfold reflected; rw [sub_sub_cancel]
  rw [← eq]
  apply h.reverse.left_loss k.reflect p (by rwa [eq])
  rw [eq,h.mirrored (show UnitPt (1-z-q z+d) from
      ⟨by linarith [h.edge k],by linarith [k.1]⟩) k.reflect,
    sub_sub_cancel,show 1-(1-z-q z+d) = z+q z-d by ring,
    h.symmetry (show UnitPt (z+q z-d) from ⟨by linarith [k.1],by linarith [h.edge k]⟩) k]
  linarith

theorem inverse_stability (h : Tent q) (f : Tent r) (k : UnitPt z)
    (b : Under (commonBound q) (addOffset (commonBound r) ε))
    (p : inputDiagonal r z < inputDiagonal q z) :
    (inputDiagonal q z-inputDiagonal r z)^2 ≤ (r z+2*(inputDiagonal q z-inputDiagonal r z))*ε := by
  unfold inputDiagonal at p ⊢
  refine f.endpoint_loss k (by linarith) (by linarith [h.pos k]) ?_
  rcases h.end_contact k with u|u
  · left
    have e := b (show UnitPt (z-q z) from ⟨sub_nonneg.mpr (h.cap k),by linarith [h.pos k,k.2]⟩) k
    rw [u,addOffset] at e
    rw [show z-r z+(z-q z-(z-r z)) = z-q z by ring]
    linarith
  · right
    have e := b k (show UnitPt (z+q z) from ⟨add_nonneg k.1 (h.pos k),by linarith [h.edge k]⟩)
    rw [u,addOffset] at e
    rw [show z+r z-(z-q z-(z-r z)) = z+q z by ring]
    linarith

end CommonBounds
