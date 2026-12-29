module

public import CommonBounds.Cap
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # One-coordinate concavification by affine majorants -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set

def Above (f : ℝ → ℝ) (p b : ℝ) : Prop := ∀ ⦃z⦄, UnitPt z → f z ≤ p*z+b

def lineValues (f : ℝ → ℝ) (x : ℝ) := {r : ℝ | ∃ p b, Above f p b ∧ r = p*x+b}
def liftRows (F : Sheet) : Sheet := fun x y => sInf (lineValues (fun z => F z y) x)

variable {F G : Sheet} {x y s t p q a b : ℝ}

theorem Copula.lines (c : Copula F) (x : ℝ) (hy : UnitPt y) :
    (lineValues (fun z => F z y) x).Nonempty :=
  ⟨0*x+y,0,y,fun _ h => by simpa using c.le_y h hy,rfl⟩

theorem line_floor (F : Sheet) (hx : UnitPt x) (y : ℝ) :
    ∀ r ∈ lineValues (fun z => F z y) x, F x y ≤ r := by
  rintro _ ⟨p,b,h,rfl⟩
  exact h hx

theorem lift_line (hx : UnitPt x) (h : Above (fun z => F z y) p b) :
    liftRows F x y ≤ p*x+b :=
  csInf_le ⟨F x y,fun _ i => line_floor F hx y _ i⟩ ⟨p,b,h,rfl⟩

theorem Copula.to_lift (c : Copula F) (hx : UnitPt x) (hy : UnitPt y) : F x y ≤ liftRows F x y :=
  le_csInf (c.lines x hy) (line_floor F hx y)

theorem Copula.lift_test (c : Copula F) (hy : UnitPt y)
    (step : ∀ p b, Above (fun z => F z y) p b → t ≤ p*x+b) : t ≤ liftRows F x y := by
  apply le_csInf (c.lines x hy)
  rintro _ ⟨p,b,h,rfl⟩
  exact step p b h

theorem Copula.lift_bend (c : Copula F) (hy : UnitPt y) :
    Bends 0 1 (fun z => liftRows F z y) := by
  intro z u v z0 zu uv v1
  unfold Chord
  rcases (zu.trans uv).eq_or_lt with h|h
  · have l := le_antisymm zu (uv.trans h.ge)
    rw [← h,← l]
    simp
  rw [mul_comm (v-z),← div_le_iff₀ (sub_pos.mpr h)]
  apply c.lift_test hy
  intro p b i
  rw [div_le_iff₀ (sub_pos.mpr h)]
  have g := lift_line ⟨z0,h.le.trans v1⟩ i
  have k := lift_line ⟨z0.trans h.le,v1⟩ i
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr uv),
    mul_le_mul_of_nonneg_left k (sub_nonneg.mpr zu)]

theorem between_sets {A B : Set ℝ} (i : A.Nonempty) (j : B.Nonempty)
    (ord : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) :
    ∃ r, (∀ x ∈ A, x ≤ r) ∧ (∀ y ∈ B, r ≤ y) := by
  obtain ⟨y,e⟩ := j
  exact ⟨sSup A,fun _ h => le_csSup ⟨y,fun _ a => ord _ a _ e⟩ h,
    fun _ h => csSup_le i (fun _ a => ord _ a _ h)⟩

/-- Exchange slopes or exchange locations, according to their order. -/
theorem Copula.swap (c : Copula F) (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1)
    (f : Above (fun z => F z s) p a) (g : Above (fun z => F z t) q b)
    (i : q ≤ p) : ∃ r, Above (fun z => F z t) p r ∧ Above (fun z => F z s) q (a+b-r) := by
  let A := {u : ℝ | ∃ z, UnitPt z ∧ u = F z t-p*z}
  let B := {u : ℝ | ∃ z, UnitPt z ∧ u = a+b+q*z-F z s}
  have o : ∀ u ∈ A, ∀ v ∈ B, u ≤ v := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨r,hr,rfl⟩
    have l := f hr
    have h := g hz
    rcases le_total r z with e|e
    · linarith only [l,h,mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr e)]
    have k := c.rect hz.1 e hr.2 s0 st t1
    unfold Mass at k
    linarith only [k,f hz,g hr]
  obtain ⟨r,l,j⟩ := between_sets (A := A) (B := B) ⟨_,0,zero_pt,rfl⟩ ⟨_,0,zero_pt,rfl⟩ o
  refine ⟨r,?_,?_⟩
  · intro u hu
    linarith only [l _ ⟨u,hu,rfl⟩]
  intro u hu
  linarith only [j _ ⟨u,hu,rfl⟩]

theorem Copula.lift_mass (c : Copula F) : Rect 0 1 (liftRows F) := by
  intro x y s t x0 xy y1 s0 st t1
  have hx : UnitPt x := ⟨x0,xy.trans y1⟩
  have hy : UnitPt y := ⟨x0.trans xy,y1⟩
  unfold Mass
  rw [← sub_le_iff_le_add]
  apply c.lift_test ⟨s0,st.trans t1⟩
  intro p a h
  rw [sub_le_comm]
  apply c.lift_test ⟨s0.trans st,t1⟩
  intro q b k
  rcases le_total p q with e|e
  · linarith only [lift_line hx k,lift_line hy h,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr xy)]
  obtain ⟨r,i,j⟩ := c.swap s0 st t1 h k e
  linarith only [lift_line hx i,lift_line hy j]

theorem Copula.lift_x (c : Copula F) (hx : UnitPt x) (hy : UnitPt y) : liftRows F x y ≤ x := by
  have h : Above (fun z => F z y) 1 0 := by
    intro z hz
    simpa only [one_mul,add_zero] using c.le_x hz hy
  simpa only [one_mul,add_zero] using lift_line hx h

theorem Copula.lift_y (c : Copula F) (hx : UnitPt x) (hy : UnitPt y) : liftRows F x y ≤ y := by
  have h : Above (fun z => F z y) 0 y := by
    intro z hz
    simpa only [zero_mul,zero_add] using c.le_y hz hy
  simpa only [zero_mul,zero_add] using lift_line hx h

theorem Copula.lift (c : Copula F) : Copula (liftRows F) where
  zeroLeft := fun _ h => le_antisymm (c.lift_x zero_pt h)
    ((c.zeroLeft h).ge.trans (c.to_lift zero_pt h))
  zeroRight := fun _ h => le_antisymm (c.lift_y h zero_pt)
    ((c.zeroRight h).ge.trans (c.to_lift h zero_pt))
  oneLeft := fun _ h => le_antisymm (c.lift_y one_pt h)
    ((c.oneLeft h).ge.trans (c.to_lift one_pt h))
  oneRight := fun _ h => le_antisymm (c.lift_x h one_pt)
    ((c.oneRight h).ge.trans (c.to_lift h one_pt))
  rect := c.lift_mass

theorem Bends.support {f : ℝ → ℝ} (h : Bends 0 1 f) (l : 0 < x) (r : x < 1) :
    ∃ p, Above f p (f x-p*x) := by
  let A := {u : ℝ | ∃ t, x < t ∧ t ≤ 1 ∧ u = (f t-f x)/(t-x)}
  let B := {u : ℝ | ∃ t, 0 ≤ t ∧ t < x ∧ u = (f x-f t)/(x-t)}
  have o : ∀ u ∈ A, ∀ v ∈ B, u ≤ v := by
    rintro _ ⟨t,i,j,rfl⟩ _ ⟨z,g,k,rfl⟩
    rw [div_le_div_iff₀ (sub_pos.mpr i) (sub_pos.mpr k)]
    have a := h g k.le i.le j
    unfold Chord at a
    linarith only [a]
  obtain ⟨p,i,j⟩ := between_sets (A := A) (B := B)
    ⟨_,1,r,le_rfl,rfl⟩ ⟨_,0,le_rfl,l,rfl⟩ o
  refine ⟨p,?_⟩
  intro z hz
  rcases lt_trichotomy x z with v|v|v
  · linarith only [(div_le_iff₀ (sub_pos.mpr v)).mp (i _ ⟨z,v,hz.2,rfl⟩)]
  · rw [v]; linarith
  linarith only [(le_div_iff₀ (sub_pos.mpr v)).mp (j _ ⟨z,hz.1,v,rfl⟩)]

def Under (F G : Sheet) : Prop :=
  ∀ ⦃x y⦄, UnitPt x → UnitPt y → F x y ≤ G x y

theorem Under.flip (h : Under F G) : Under (transposeSheet F) (transposeSheet G) := fun _ _ x y => h y x

theorem Copula.lift_under (c : Copula F) (h : Under F G)
    (f : ∀ ⦃y⦄, UnitPt y → Bends 0 1 (fun x => G x y)) : Under (liftRows F) G := by
  intro x y hx hy
  rcases hx.1.eq_or_lt with e|l
  · subst x
    exact (c.lift.zeroLeft hy).le.trans ((c.zeroLeft hy).ge.trans (h zero_pt hy))
  rcases hx.2.eq_or_lt with e|r
  · subst x
    exact (c.lift.oneLeft hy).le.trans ((c.oneLeft hy).ge.trans (h one_pt hy))
  obtain ⟨p,i⟩ := (f hy).support l r
  have t : Above (fun z => F z y) p (G x y-p*x) :=
    fun _ hz => (h hz hy).trans (i hz)
  linarith only [lift_line hx t]

end CommonBounds
