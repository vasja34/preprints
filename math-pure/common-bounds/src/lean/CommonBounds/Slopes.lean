module

public import CommonBounds.Cap
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Secants, joins and tangency on an interval -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {f g p : ℝ → ℝ} {x y z l r u : ℝ}

def piecewiseJoin (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) := if t ≤ c then f t else g t

theorem join_cont (a : Continuous f) (b : Continuous g) (eq : f u = g u) :
    Continuous (piecewiseJoin u f g) := by
  refine continuous_if_le continuous_id' continuous_const a.continuousOn b.continuousOn ?_
  intro t h
  change t = u at h
  exact h.symm ▸ eq

theorem join_deriv {p q : ℝ → ℝ} (eq : f u = g u) (pq : p u = q u)
    (left : x ≤ u → HasDerivAt f (p x) x) (right : u ≤ x → HasDerivAt g (q x) x) :
    HasDerivAt (piecewiseJoin u f g) (piecewiseJoin u p q x) x := by
  rcases lt_trichotomy x u with h|h|h
  · rw [show piecewiseJoin u p q x = p x from ite_eq_left h.le]
    exact (left h.le).congr_of_eventuallyEq <|
      (gt_mem_nhds h).mono fun _ ht => ite_eq_left (le_of_lt ht)
  · subst x
    rw [show piecewiseJoin u p q u = p u from ite_eq_left le_rfl]
    have a : HasDerivWithinAt (piecewiseJoin u f g) (p u) (Iic u) u :=
      (left le_rfl).hasDerivWithinAt.congr (fun _ ht => ite_eq_left ht) (ite_eq_left le_rfl)
    have b : HasDerivWithinAt (piecewiseJoin u f g) (p u) (Ici u) u := by
      rw [pq]
      refine (right le_rfl).hasDerivWithinAt.congr ?_ ((ite_eq_left le_rfl).trans eq)
      intro t ht
      rcases eq_or_lt_of_le (show u ≤ t from ht) with rfl|w
      · exact (ite_eq_left le_rfl).trans eq
      · exact ite_eq_right (not_le_of_gt w)
    exact (a.union b).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [show piecewiseJoin u p q x = q x from ite_eq_right h.not_ge]
    exact (right h.le).congr_of_eventuallyEq <|
      (lt_mem_nhds h).mono fun _ ht => ite_eq_right (not_le_of_gt ht)

def Smooth (r : ℝ) (f p : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ ⦃x⦄, 0 < x → x < r → HasDerivAt f (p x) x

theorem Smooth.sec (a : Smooth r f p) (hx : 0 ≤ x) (xy : x < y) (hy : y ≤ r) :
    ∃ w ∈ Ioo x y, p w * (y-x) = f y - f x := by
  obtain ⟨w,s,e⟩ := exists_hasDerivAt_eq_slope f p xy a.1.continuousOn
    (fun _ h => a.2 (hx.trans_lt h.1) (h.2.trans_le hy))
  exact ⟨w,s,(eq_div_iff (sub_pos.mpr xy).ne').mp e⟩

theorem Smooth.inc (a : Smooth r f p) (pos : ∀ ⦃t⦄, 0 < t → t < r → 0 ≤ p t)
    (hx : 0 ≤ x) (xy : x ≤ y) (hy : y ≤ r) : f x ≤ f y := by
  rcases eq_or_lt_of_le xy with e|t
  · exact e ▸ le_rfl
  obtain ⟨w,z,hw⟩ := a.sec hx t hy
  have v := pos (hx.trans_lt z.1) (z.2.trans_le hy)
  linarith only [hw,mul_nonneg v (sub_nonneg.mpr xy)]

theorem Smooth.bend (a : Smooth r f p)
    (dec : ∀ ⦃t s⦄, 0 < t → t ≤ s → s < r → p s ≤ p t) : Bends 0 r f := by
  intro x y z hx xy yz hz
  rcases eq_or_lt_of_le xy with e|h
  · subst y
    unfold Chord
    simp
  rcases eq_or_lt_of_le yz with e|k
  · subst z
    unfold Chord
    simp
  obtain ⟨u,m,u'⟩ := a.sec hx h (yz.trans hz)
  obtain ⟨v,n,v'⟩ := a.sec (hx.trans xy) k hz
  have t := dec (hx.trans_lt m.1) (m.2.trans n.1).le (n.2.trans_le hz)
  have z' := mul_le_mul_of_nonneg_right t (mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr yz))
  unfold Chord
  linarith only [z',congrArg (fun d => d * (z-y)) u',congrArg (fun d => d * (y-x)) v']

end CommonBounds
