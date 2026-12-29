module

public import CommonBounds.Alternate
public import CommonBounds.Witness

/-! # A single copula obtained by interpolating pairs of constraints -/

@[expose] public section
noncomputable section
namespace CommonBounds

def Increasing (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ 1 → f x ≤ f y

def rowMix (l u c : ℝ → ℝ) : Sheet := fun x y =>
  (1-c y)*min x (l y) + c y*min x (u y)

structure Knots (l u c : ℝ → ℝ) : Prop where
  bounds : ∀ ⦃y⦄, UnitPt y → 0 ≤ l y ∧ l y ≤ y ∧ y ≤ u y ∧ u y ≤ 1
  wt : ∀ ⦃y⦄, UnitPt y → UnitPt (c y)
  mean : ∀ ⦃y⦄, UnitPt y → (1-c y)*l y + c y*u y = y
  left : Increasing l
  right : Increasing u
  middle : Increasing c

variable {l u c : ℝ → ℝ} {x y s t : ℝ} {F : Sheet}

theorem Knots.first (h : Knots l u c) (hy : UnitPt y) (i : x ≤ l y) :
    rowMix l u c x y = x := by
  obtain ⟨_,a,b,_⟩ := h.bounds hy
  rw [rowMix,min_eq_left i,min_eq_left ((i.trans a).trans b)]
  ring

theorem Knots.last (h : Knots l u c) (hy : UnitPt y) (i : u y ≤ x) :
    rowMix l u c x y = y := by
  obtain ⟨_,a,b,_⟩ := h.bounds hy
  rw [rowMix,min_eq_right (a.trans (b.trans i)),min_eq_right i,h.mean hy]

theorem Knots.rect (h : Knots l u c) : Rect 0 1 (rowMix l u c) := by
  intro a b s t _ ab _ s0 st t1
  have hs : UnitPt s := ⟨s0,st.trans t1⟩
  obtain ⟨_,i,j,_⟩ := h.bounds hs
  have m := min_mass ab (i.trans j)
  have d := h.middle s0 st t1
  have e := h.wt ⟨s0.trans st,t1⟩
  unfold Mass rowMix
  linarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr d),
    mul_le_mul_of_nonneg_left (min_mass ab (h.left s0 st t1)) (sub_nonneg.mpr e.2),
    mul_le_mul_of_nonneg_left (min_mass ab (h.right s0 st t1)) e.1]

theorem Knots.copula (h : Knots l u c) : Copula (rowMix l u c) where
  zeroLeft := fun _ e => h.first e (h.bounds e).1
  zeroRight := by
    intro x hx
    have r : 0 ≤ rowMix l u c x 0 := by
      have a := h.bounds zero_pt
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (h.wt zero_pt).2) (le_min hx.1 a.1))
        (mul_nonneg (h.wt zero_pt).1 (le_min hx.1 a.2.2.1))
    apply le_antisymm _ r
    unfold rowMix
    have i := h.mean zero_pt
    linarith only [i, mul_le_mul_of_nonneg_left (min_le_right x (l 0))
      (sub_nonneg.mpr (h.wt zero_pt).2),
      mul_le_mul_of_nonneg_left (min_le_right x (u 0)) (h.wt zero_pt).1]
  oneLeft := fun _ e => h.last e (h.bounds e).2.2.2
  oneRight := by
    intro x hx
    obtain ⟨_,i,j,k⟩ := h.bounds one_pt
    have e := le_antisymm k j
    have m := h.mean one_pt
    rw [e] at m
    rw [rowMix,e,min_eq_left hx.2]
    by_cases p : x ≤ l 1
    · rw [min_eq_left p]
      ring
    have a : c 1 = 1 := by
      have r : 1-l 1 ≠ 0 := by linarith [hx.2]
      apply (mul_left_cancel₀ r)
      linarith
    rw [a]
    ring
  rect := h.rect

theorem Knots.under (h : Knots l u c) (b : ∀ ⦃y⦄, UnitPt y → Bends 0 1 (fun t => F t y))
    (low : ∀ ⦃y⦄, UnitPt y → l y ≤ F (l y) y) (up : ∀ ⦃y⦄, UnitPt y → y ≤ F (u y) y)
    (start : ∀ ⦃y⦄, UnitPt y → 0 ≤ F 0 y) (stop : ∀ ⦃y⦄, UnitPt y → y ≤ F 1 y) :
    Under (rowMix l u c) F := by
  intro x y hx hy
  obtain ⟨i,j,k,m⟩ := h.bounds hy
  have r := b hy
  rcases le_total x (l y) with g|g
  · rw [h.first hy g]
    rcases g.eq_or_lt with e|e
    · rw [e]; exact low hy
    have t := r le_rfl hx.1 g (j.trans hy.2)
    unfold Chord at t
    apply le_of_mul_le_mul_left _ (hx.1.trans_lt e)
    linarith only [t,mul_le_mul_of_nonneg_left (low hy) hx.1,
      mul_nonneg (sub_nonneg.mpr g) (start hy)]
  rcases le_total (u y) x with d|d
  · rw [h.last hy d]
    rcases d.eq_or_lt with e|e
    · rw [← e]; exact up hy
    have t := r (hy.1.trans k) d hx.2 le_rfl
    unfold Chord at t
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (e.trans_le hx.2))
    linarith only [t,mul_le_mul_of_nonneg_left (up hy) (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left (stop hy) (sub_nonneg.mpr d)]
  rcases g.eq_or_lt with e|e
  · rw [h.first hy e.ge,← e]; exact low hy
  have t := r i g d m
  unfold Chord at t
  rw [rowMix,min_eq_right g,min_eq_left d]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (e.trans_le d))
  linarith only [t,mul_le_mul_of_nonneg_left (low hy) (sub_nonneg.mpr d),
    mul_le_mul_of_nonneg_left (up hy) (sub_nonneg.mpr g),
    congrArg (fun u' => (x-l y)*u') (h.mean hy)]

end CommonBounds
