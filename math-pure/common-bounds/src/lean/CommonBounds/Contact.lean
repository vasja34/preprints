module

public import CommonBounds.Centre

/-! # Testing the whole family on two oriented curves -/

@[expose] public section
noncomputable section
namespace CommonBounds

/-- One oriented curve, up to the matching point. -/
structure Gate (δ w : ℝ → ℝ) (a b m : ℝ) : Prop where
  left : 0 ≤ a
  lo : a ≤ m
  hi : m ≤ b
  right : b ≤ 1
  order : ∀ ⦃t⦄, 0 ≤ t → t ≤ a → t ≤ w t
  top : ∀ ⦃t⦄, 0 ≤ t → t ≤ a → w t ≤ b
  hit : ∀ ⦃t⦄, 0 ≤ t → t ≤ a → ∃ C, BelowDiag δ C ∧ C t (w t) = t
  shadow : ∀ ⦃y⦄, 0 ≤ y → y ≤ b → ∃ t, 0 ≤ t ∧ t ≤ a ∧ w t = y ∧
    ∀ ⦃C⦄, BelowDiag δ C → ∀ ⦃x⦄, 0 ≤ x → x ≤ y → x ≤ m → C x y ≤ t

def Tests (B : Sheet) (w : ℝ → ℝ) (a ε : ℝ) : Prop :=
  Meets (fun x y => B x y + ε) a w

def Within (δ : ℝ → ℝ) (B : Sheet) (ε : ℝ) : Prop :=
  Covers (BelowDiag δ) (fun x y => B x y + ε)

variable {x y t a b m ε : ℝ} {δ w w' : ℝ → ℝ} {C D : Sheet}

theorem Gate.unit (g : Gate δ w a b m) (l : 0 ≤ t) (r : t ≤ a) :
    UnitPt t ∧ UnitPt (w t) :=
  ⟨⟨l,r.trans (g.lo.trans (g.hi.trans g.right))⟩,
   ⟨l.trans (g.order l r),(g.top l r).trans g.right⟩⟩

theorem Gate.nonempty (g : Gate δ w a b m) : ∃ C, BelowDiag δ C := by
  obtain ⟨F,i,_⟩ := g.hit le_rfl g.left
  exact ⟨F,i⟩

theorem Gate.meets (g : Gate δ w a b m) (c : Covers (BelowDiag δ) D) :
    Meets D a w := by
  intro t l r
  obtain ⟨F,i,j⟩ := g.hit l r
  obtain ⟨u,v⟩ := g.unit l r
  exact ⟨j.symm.trans_le (c i u v),j.symm.trans_le (c i.flip v u)⟩

theorem Gate.low_side (g : Gate δ w a b m) (f : BelowDiag δ C)
    (d : Copula D) (p : Tests D w a ε)
    (hx : UnitPt x) (hy : UnitPt y) (xy : x ≤ y) (xm : x ≤ m) (yb : y ≤ b) :
    C x y ≤ D x y + ε := by
  obtain ⟨t,t0,ta,e,h⟩ := g.shadow hy.1 yb
  have c : t ≤ D t y + ε := by
    rw [← e]
    exact (p t0 ta).1
  have u := (g.unit t0 ta).1
  rcases le_total t x with r|r
  · linarith only [h f hx.1 xy xm,c,d.mono_x t0 r hx.2 hy]
  linarith only [f.1.le_x hx hy,c,d.lip_x hx.1 r u.2 hy]

theorem Gate.ordered (g : Gate δ w a b m) (j : Gate (reflectedCeiling δ) w' (1-b) (1-a) (1-m))
    (f : BelowDiag δ C) (d : Copula D) (p : Tests D w a ε)
    (q : Tests (survivalTransform D) w' (1-b) ε)
    (hx : UnitPt x) (hy : UnitPt y) (xy : x ≤ y) : C x y ≤ D x y + ε := by
  have high : a ≤ x → m ≤ y → C x y ≤ D x y + ε := by
    intro ax my
    have h := j.low_side f.survival.flip d.survival.flip (ε := ε) (Meets.flip q)
      hy.reflect hx.reflect (sub_le_sub_left xy _) (sub_le_sub_left my _) (sub_le_sub_left ax _)
    unfold transposeSheet survivalTransform at h
    rw [sub_sub_cancel,sub_sub_cancel] at h
    linarith
  rcases le_total y b with u|u
  · rcases le_total x m with i|i
    · exact g.low_side f d p hx hy xy i u
    exact high (g.lo.trans i) (i.trans xy)
  rcases le_total a x with v|v
  · exact high v (g.hi.trans u)
  have t : x ≤ D x (w x) + ε := (p hx.1 v).1
  have e := (g.unit hx.1 v).2
  linarith only [t,d.mono_y hx e.1 ((g.top hx.1 v).trans u) hy.2,f.1.le_x hx hy]

theorem survival_flip (D : Sheet) : survivalTransform (transposeSheet D) = transposeSheet (survivalTransform D) := by
  funext x y
  unfold survivalTransform transposeSheet
  rw [add_comm x y]

theorem Gate.iff_tests (g : Gate δ w a b m) (j : Gate (reflectedCeiling δ) w' (1-b) (1-a) (1-m))
    (d : Copula D) (ε : ℝ) :
    Within δ D ε ↔ Tests D w a ε ∧ Tests (survivalTransform D) w' (1-b) ε := by
  constructor
  · intro h
    refine ⟨g.meets h, j.meets ?_⟩
    have k := Covers.survival h
    intro F f x y hx hy
    have r := k f hx hy
    unfold survivalTransform at *
    linarith
  rintro ⟨p,q⟩ F f x y hx hy
  rcases le_total x y with xy|xy
  · exact g.ordered j f d p q hx hy xy
  have t : Tests (survivalTransform (transposeSheet D)) w' (1-b) ε := by
    rw [survival_flip]
    exact Meets.flip q
  exact g.ordered (C := transposeSheet F) (D := transposeSheet D) (x := y) (y := x) j f.flip d.flip (Meets.flip p) t hy hx xy

end CommonBounds
