module

public import CommonBounds.Square

/-! # Clipping a surface at uniform margins -/

@[expose] public section
noncomputable section
namespace CommonBounds

def clipMargins (F : Sheet) : Sheet := fun x y => min (min x y) (F x y)

structure Surface (r : ℝ) (F : Sheet) : Prop where
  pos : ∀ ⦃x y⦄, 0 ≤ x → x ≤ r → 0 ≤ y → y ≤ r → 0 ≤ F x y
  mono_x : ∀ ⦃x y u⦄, 0 ≤ x → x ≤ y → y ≤ r → 0 ≤ u → u ≤ r → F x u ≤ F y u
  mono_y : ∀ ⦃x y u⦄, 0 ≤ x → x ≤ y → y ≤ r → 0 ≤ u → u ≤ r → F u x ≤ F u y
  bend : Separate 0 r F
  rect : Rect 0 r F

variable {F G : Sheet} {r l x y z u : ℝ} {f g : ℝ → ℝ}

theorem Chord.infimum (a : Chord f x y z) (b : Chord g x y z) (xy : x ≤ y) (yz : y ≤ z) :
    Chord (fun t => min (f t) (g t)) x y z := by
  unfold Chord at *
  have step (d : ℝ → ℝ) (h : Chord d x y z)
      (hx : min (f x) (g x) ≤ d x) (hz : min (f z) (g z) ≤ d z) :
      (z-y)*min (f x) (g x) + (y-x)*min (f z) (g z) ≤ (z-x)*d y :=
    (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr yz))
      (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr xy))).trans h
  dsimp only
  rcases le_total (f y) (g y) with p | p
  · rw [min_eq_left p]
    exact step f a (min_le_left _ _) (min_le_left _ _)
  · rw [min_eq_right p]
    exact step g b (min_le_right _ _) (min_le_right _ _)

theorem Separate.clip (a : Separate l r F) : Separate l r (clipMargins F) := by
  constructor
  · intro t tl tr x y z xl xy yz zr
    have i : Chord (fun s => s) x y z := by unfold Chord; linarith
    have c : Chord (fun _ => t) x y z := by unfold Chord; linarith
    exact (i.infimum c xy yz).infimum (a.1 tl tr xl xy yz zr) xy yz
  · intro t tl tr x y z xl xy yz zr
    have i : Chord (fun s => s) x y z := by unfold Chord; linarith
    have c : Chord (fun _ => t) x y z := by unfold Chord; linarith
    exact (c.infimum i xy yz).infimum (a.2 tl tr xl xy yz zr) xy yz

theorem Bends.lip (hf : Bends 0 r f) (f0 : 0 ≤ f 0) (x0 : 0 ≤ x)
    (xy : x ≤ y) (yr : y ≤ r) (fy : f y ≤ y) : f y - f x ≤ y - x := by
  rcases eq_or_lt_of_le (x0.trans xy) with e|p
  · have q : x = y := by linarith
    simp [q]
  have h := hf le_rfl x0 xy yr
  unfold Chord at h
  apply le_of_mul_le_mul_left _ p
  nlinarith [mul_nonneg (sub_nonneg.mpr xy) f0,
    mul_le_mul_of_nonneg_left fy (sub_nonneg.mpr xy)]

theorem Surface.clip_rect (a : Surface r F) : Rect 0 r (clipMargins F) := by
  intro x y s t x0 xy yr s0 st tr
  let A := clipMargins F
  have hx (p q) : A p q ≤ p := (min_le_left _ _).trans (min_le_left _ _)
  have hy (p q) : A p q ≤ q := (min_le_left _ _).trans (min_le_right _ _)
  have xr := xy.trans yr
  have sr := st.trans tr
  have inx : A x t ≤ A y t :=
    min_le_min (min_le_min xy le_rfl) (a.mono_x x0 xy yr (s0.trans st) tr)
  have iny : A y s ≤ A y t :=
    min_le_min (min_le_min le_rfl st) (a.mono_y s0 st tr (x0.trans xy) yr)
  change A x t + A y s ≤ A x s + A y t
  by_cases l : min x s ≤ F x s
  · have e : A x s = min x s := min_eq_left l
    rcases le_total x s with g|g
    · rw [e,min_eq_left g]
      exact add_le_add (hx _ _) iny
    · rw [e,min_eq_right g, add_comm (A x t)]
      exact add_le_add (hy _ _) inx
  have e : A x s = F x s := min_eq_right (le_of_not_ge l)
  by_cases h : min y t ≤ F y t
  · have d : A y t = min y t := min_eq_left h
    rcases le_total y t with g|g
    · have p : 0 ≤ A 0 s := le_min (le_min le_rfl s0) (a.pos le_rfl (x0.trans xr) s0 sr)
      have q : A y s - A x s ≤ y - x :=
        (a.bend.clip.1 s0 sr).lip p x0 xy yr (hx _ _)
      rw [d,min_eq_left g]
      linarith only [q,hx x t]
    · have p : 0 ≤ A x 0 := le_min (le_min x0 le_rfl) (a.pos x0 xr le_rfl (s0.trans sr))
      have q : A x t - A x s ≤ t - s :=
        (a.bend.clip.2 x0 xr).lip p s0 st tr (hy _ _)
      rw [d,min_eq_right g]
      linarith only [q,hy y s]
  have d : A y t = F y t := min_eq_right (le_of_not_ge h)
  rw [e,d]
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (a.rect x0 xy yr s0 st tr)

theorem Surface.shaped (a : Surface 1 F)
    (lx : ∀ ⦃x⦄, UnitPt x → x ≤ F x 1) (ly : ∀ ⦃y⦄, UnitPt y → y ≤ F 1 y) :
    Shaped (clipMargins F) where
  zeroLeft := by
    intro u hu
    exact le_antisymm ((min_le_left _ _).trans (min_le_left _ _))
      (le_min (le_min le_rfl hu.1) (a.pos le_rfl zero_le_one hu.1 hu.2))
  zeroRight := by
    intro u hu
    exact le_antisymm ((min_le_left _ _).trans (min_le_right _ _))
      (le_min (le_min hu.1 le_rfl) (a.pos hu.1 hu.2 le_rfl zero_le_one))
  oneLeft := by
    intro u hu
    exact le_antisymm ((min_le_left _ _).trans (min_le_right _ _))
      (le_min (le_min hu.2 le_rfl) (ly hu))
  oneRight := by
    intro u hu
    exact le_antisymm ((min_le_left _ _).trans (min_le_left _ _))
      (le_min (le_min le_rfl hu.2) (lx hu))
  rect := a.clip_rect
  bend := a.bend.clip

theorem Shaped.raise (a : Shaped F) {e : ℝ} (he : 0 ≤ e) :
    Shaped (clipMargins (fun x y => F x y + e)) := by
  apply Surface.shaped
  · constructor
    · intro x y x0 x1 y0 y1
      exact add_nonneg (a.nonneg ⟨x0,x1⟩ ⟨y0,y1⟩) he
    · intro x y u x0 xy y1 u0 u1
      exact add_le_add_left (a.mono_x x0 xy y1 ⟨u0,u1⟩) e
    · intro x y u x0 xy y1 u0 u1
      exact add_le_add_left (a.mono_y ⟨u0,u1⟩ x0 xy y1) e
    · constructor
      · intro t tl tr x y z xl xy yz zr
        have g := a.bend.1 tl tr xl xy yz zr
        unfold Chord at *
        linarith
      · intro t tl tr x y z xl xy yz zr
        have g := a.bend.2 tl tr xl xy yz zr
        unfold Chord at *
        linarith
    · intro x y s t xl xy yr sl st tr
      have g := a.rect xl xy yr sl st tr
      unfold Mass at *
      linarith
  · intro x hx
    rw [a.oneRight hx]
    exact le_add_of_nonneg_right he
  · intro y hy
    rw [a.oneLeft hy]
    exact le_add_of_nonneg_right he

/-- Deficit sublevel sets survive passage to a least shaped majorant. -/
theorem LeastBound.tolerance {P : Sheet → Prop} (h : LeastBound P G)
    (members : ∀ ⦃C⦄, P C → Copula C) (a : Shaped F) {e : ℝ} (he : 0 ≤ e) :
    (∀ ⦃C⦄, P C → ∀ ⦃s t⦄, UnitPt s → UnitPt t → C s t ≤ F s t + e) ↔
    ∀ ⦃s t⦄, UnitPt s → UnitPt t → G s t ≤ F s t + e := by
  constructor
  · intro b
    have c : Covers P (clipMargins (fun x y => F x y + e)) := by
      intro C m s t hs ht
      exact le_min (le_min ((members m).le_x hs ht) ((members m).le_y hs ht)) (b m hs ht)
    intro s t hs ht
    exact (h.2.2 (a.raise he) c hs ht).trans (min_le_right _ _)
  · intro b C c s t hs ht
    exact (h.2.1 c hs ht).trans (b hs ht)

end CommonBounds
