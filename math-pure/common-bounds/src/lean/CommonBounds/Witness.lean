module

public import CommonBounds.Square

/-! # One-dimensional data giving a copula and its complete diagonal -/

@[expose] public section
noncomputable section
namespace CommonBounds

structure Track (T : ℝ → ℝ) : Prop where
  start : T 0 = 0
  inc : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ 1 → T s ≤ T t
  residual : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ 1 → s - T s ≤ t - T t

def draw (T : ℝ → ℝ) : Sheet := fun x y =>
  min (T x) y + max 0 (x - T x + y - 1)

variable {T d : ℝ → ℝ} {x y s t a q u v : ℝ}
theorem Track.range (h : Track T) (hx : UnitPt x) : 0 ≤ T x ∧ T x ≤ x := by
  have m := h.inc le_rfl hx.1 hx.2
  have n := h.residual le_rfl hx.1 hx.2
  rw [h.start] at m n
  exact ⟨m, by linarith⟩

theorem min_mass (xy : x ≤ y) (st : s ≤ t) :
    min x t + min y s ≤ min x s + min y t := by
  rcases le_total x s with hx|hs
  · rw [min_eq_left hx,min_eq_left (hx.trans st)]
    exact add_le_add le_rfl (min_le_min le_rfl st)
  · rw [min_eq_right hs,min_eq_right (hs.trans xy),add_comm (min x t)]
    exact add_le_add le_rfl (min_le_min xy le_rfl)

theorem ramp_mass (xy : x ≤ y) (st : s ≤ t) :
    max 0 (x+t-1) + max 0 (y+s-1) ≤ max 0 (x+s-1) + max 0 (y+t-1) := by
  rcases le_total 0 (x+t-1) with h|h
  · rw [max_eq_right h]
    rcases le_total 0 (y+s-1) with k|k
    · rw [max_eq_right k]
      linarith [le_max_right 0 (x+s-1),le_max_right 0 (y+t-1)]
    · rw [max_eq_left k]
      linarith [le_max_left 0 (x+s-1),le_max_right 0 (y+t-1)]
  · rw [max_eq_left h]
    exact add_le_add (le_max_left _ _) (max_le_max le_rfl (by linarith))

theorem Track.copula (h : Track T) : Copula (draw T) where
  zeroLeft := by
    intro u hu
    unfold draw
    rw [h.start,min_eq_left hu.1, max_eq_left (by linarith [hu.2]), zero_add]
  zeroRight := by
    intro u hu
    unfold draw
    rw [min_eq_right (h.range hu).1,max_eq_left (by linarith [(h.range hu).1,hu.2]), zero_add]
  oneLeft := by
    intro u _
    unfold draw
    rcases le_total (T 1) u with l|l
    · rw [min_eq_left l,max_eq_right (by linarith)]
      ring
    · rw [min_eq_right l,max_eq_left (by linarith), add_zero]
  oneRight := by
    intro u hu
    unfold draw
    have e := (h.range hu).2
    rw [min_eq_left (e.trans hu.2),max_eq_right (by linarith)]
    ring
  rect := by
    intro x y s t x0 xy y1 _ st _
    unfold Mass draw
    linarith only [min_mass (h.inc x0 xy y1) st, ramp_mass (h.residual x0 xy y1) st]

theorem Track.diagonal (h : Track T) (hx : UnitPt x) :
    draw T x x = max (T x) (2*x-1) := by
  unfold draw
  rw [min_eq_left (h.range hx).2]
  rcases le_total (T x) (2*x-1) with r|r
  · rw [max_eq_right r, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left r,max_eq_left (by linarith), add_zero]

theorem Track.obeys (h : Track T)
    (b : ∀ ⦃x⦄, UnitPt x → T x ≤ d x) (m : ∀ ⦃x⦄, UnitPt x → 2*x-1 ≤ d x) :
    BelowDiag d (draw T) := by
  refine ⟨h.copula,?_⟩
  intro x hx
  rw [h.diagonal hx]
  exact max_le (b hx) (m hx)

theorem Track.fills (h : Track T) (hx : UnitPt x) (hy : UnitPt y)
    (w : y ≤ T x) : draw T x y = y := by
  apply le_antisymm (h.copula.le_y hx hy)
  unfold draw
  rw [min_eq_right w]
  exact le_add_of_nonneg_right (le_max_left _ _)

def rampTrackValue (a q : ℝ) (t : ℝ) := min a (max 0 (t-q))

theorem ramp_track (ha : 0 ≤ a) (hq : 0 ≤ q) : Track (rampTrackValue a q) where
  start := by
    unfold rampTrackValue
    rw [max_eq_left (by linarith),min_eq_right ha]
  inc := by
    intro s t _ st _
    exact min_le_min le_rfl (max_le_max le_rfl (by linarith))
  residual := by
    intro s t _ st _
    unfold rampTrackValue
    rcases le_total a (max 0 (s-q)) with e|e
    · rw [min_eq_left e]
      linarith [min_le_left a (max 0 (t-q))]
    · rw [min_eq_right e]
      rcases le_total 0 (t-q) with k|k
      · rw [max_eq_right k]
        linarith [min_le_right a (t-q),le_max_right 0 (s-q)]
      · rw [max_eq_left k]
        linarith [min_le_right a (0:ℝ),le_max_left 0 (s-q)]

theorem ramp_hit (ha : UnitPt a) (hu : UnitPt u) (au : a ≤ u) :
    draw (rampTrackValue a (u-a)) u a = a := by
  apply (ramp_track ha.1 (sub_nonneg.mpr au)).fills hu ha
  exact le_min le_rfl (le_max_of_le_right (by linarith))

def reflectedCeiling (d : ℝ → ℝ) (s : ℝ) := 2*s - 1 + d (1-s)

theorem BelowDiag.flip {C : Sheet} (c : BelowDiag d C) : BelowDiag d (transposeSheet C) :=
  ⟨c.1.flip,c.2⟩

theorem BelowDiag.survival {C : Sheet} (c : BelowDiag d C) :
    BelowDiag (reflectedCeiling d) (survivalTransform C) := by
  refine ⟨c.1.survival,?_⟩
  intro t ht
  unfold survivalTransform reflectedCeiling
  linarith only [c.2 ht.reflect]

theorem pad_invol (d : ℝ → ℝ) : reflectedCeiling (reflectedCeiling d) = d := by
  funext t
  unfold reflectedCeiling
  rw [sub_sub_cancel]
  ring

theorem survival_invol (C : Sheet) : survivalTransform (survivalTransform C) = C := by
  funext x y
  unfold survivalTransform
  rw [sub_sub_cancel, sub_sub_cancel]
  ring

theorem Covers.survival {C : Sheet} (c : Covers (BelowDiag d) C) :
    Covers (BelowDiag (reflectedCeiling d)) (survivalTransform C) := by
  intro D h x y hx hy
  have t := h.survival
  rw [pad_invol] at t
  have hxy := c t hx.reflect hy.reflect
  unfold survivalTransform at *
  rw [sub_sub_cancel,sub_sub_cancel] at hxy
  linarith

end CommonBounds
