module

public import CommonBounds.Compare

/-! # Gluing two formulas over a shared square -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {x y z t s u a b : ℝ} {f : ℝ → ℝ} {G L R : Sheet}

theorem Chord.chain (c : Chord f x y z) (d : Chord f y z u) (xy : x ≤ y)
    (yz : y < z) (zu : z ≤ u) : Chord f x y u ∧ Chord f x z u := by
  unfold Chord at *
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr yz)
    linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (yz.le.trans zu)),
      mul_le_mul_of_nonneg_left d (sub_nonneg.mpr xy)]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr yz)
    linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr zu),
      mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (xy.trans yz.le))]

theorem Bends.overlap (ab : a < b) (l : Bends 0 b f) (r : Bends a 1 f) : Bends 0 1 f := by
  intro x y z hx xy yz hz
  by_cases i : z ≤ b
  · exact l hx xy yz i
  by_cases j : a ≤ x
  · exact r j xy yz hz
  have xa := le_of_not_ge j
  have bz := le_of_not_ge i
  rcases le_total y a with e|e
  · have d := (l (hx.trans xy) e ab.le le_rfl).chain (r le_rfl ab.le bz hz) e ab bz
    exact ((l hx xy (e.trans ab.le) le_rfl).chain d.2 xy (e.trans_lt ab) bz).1
  rcases le_total b y with k|k
  · have d := (l hx xa ab.le le_rfl).chain (r le_rfl ab.le k (yz.trans hz)) xa ab k
    exact (d.1.chain (r le_rfl (ab.le.trans k) yz hz) xa (ab.trans_le k) yz).2
  rcases k.eq_or_lt with w|w
  · subst y
    exact ((l hx xa ab.le le_rfl).chain (r le_rfl ab.le bz hz) xa ab bz).2
  exact ((l hx xy k le_rfl).chain (r e k bz hz) xy w bz).1

theorem Bends.transfer {g : ℝ → ℝ} {l r i j : ℝ} (h : Bends l r f)
    (hl : l ≤ i) (hr : j ≤ r) (eq : ∀ ⦃t⦄, i ≤ t → t ≤ j → g t = f t) :
    Bends i j g := by
  intro p q s pl pq qs sr
  unfold Chord
  rw [eq pl ((pq.trans qs).trans sr), eq (pl.trans (pq.trans qs)) sr, eq (pl.trans pq) (qs.trans sr)]
  exact h (hl.trans pl) pq qs (sr.trans hr)

theorem Mass.cut_x (c : Mass G x z s t) (d : Mass G z y s t) : Mass G x y s t := by
  unfold Mass at *
  linarith

theorem Mass.cut_y (c : Mass G x y s z) (d : Mass G x y z t) : Mass G x y s t := by
  unfold Mass at *
  linarith

def Low (a b x y : ℝ) : Prop := x ≤ a ∨ y ≤ a ∨ (x ≤ b ∧ y ≤ b)
def High (a b x y : ℝ) : Prop := b ≤ x ∨ b ≤ y ∨ (a ≤ x ∧ a ≤ y)

structure Patch (a b : ℝ) (L R G : Sheet) : Prop where
  left : 0 ≤ a
  span : a < b
  right : b ≤ 1
  lo : ∀ ⦃x y⦄, UnitPt x → UnitPt y → Low a b x y → G x y = L x y
  hi : ∀ ⦃x y⦄, UnitPt x → UnitPt y → High a b x y → G x y = R x y

theorem Patch.low_mass (p : Patch a b L R G) (h : Rect 0 1 L) (x0 : 0 ≤ x)
    (xy : x ≤ y) (y1 : y ≤ 1) (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1)
    (e : Low a b y t) : Mass G x y s t := by
  have q : ∀ ⦃i j⦄, 0 ≤ i → i ≤ y → 0 ≤ j → j ≤ t → G i j = L i j := by
    intro i j i0 iy j0 jt
    apply p.lo ⟨i0,iy.trans y1⟩ ⟨j0,jt.trans t1⟩
    rcases e with g|g|g
    · exact Or.inl (iy.trans g)
    · exact Or.inr (Or.inl (jt.trans g))
    exact Or.inr (Or.inr ⟨iy.trans g.1,jt.trans g.2⟩)
  unfold Mass
  rw [q x0 xy (s0.trans st) le_rfl, q (x0.trans xy) le_rfl s0 st,
    q x0 xy s0 st, q (x0.trans xy) le_rfl (s0.trans st) le_rfl]
  exact h x0 xy y1 s0 st t1

theorem Patch.high_mass (p : Patch a b L R G) (h : Rect 0 1 R) (x0 : 0 ≤ x)
    (xy : x ≤ y) (y1 : y ≤ 1) (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1)
    (e : High a b x s) : Mass G x y s t := by
  have q : ∀ ⦃i j⦄, x ≤ i → i ≤ 1 → s ≤ j → j ≤ 1 → G i j = R i j := by
    intro i j xi i1 sj j1
    apply p.hi ⟨x0.trans xi,i1⟩ ⟨s0.trans sj,j1⟩
    rcases e with g|g|g
    · exact Or.inl (g.trans xi)
    · exact Or.inr (Or.inl (g.trans sj))
    exact Or.inr (Or.inr ⟨g.1.trans xi,g.2.trans sj⟩)
  unfold Mass
  rw [q le_rfl (xy.trans y1) st t1, q xy y1 le_rfl (st.trans t1),
    q le_rfl (xy.trans y1) le_rfl (st.trans t1), q xy y1 st t1]
  exact h x0 xy y1 s0 st t1

theorem Patch.rect (p : Patch a b L R G) (l : Rect 0 1 L) (r : Rect 0 1 R) :
    Rect 0 1 G := by
  intro x y s t x0 xy y1 s0 st t1
  have a1 := p.span.le.trans p.right
  have piece : ∀ ⦃u⦄, a ≤ u → u ≤ y → Mass G u y s t := by
    intro u au uy
    have u0 := p.left.trans au
    rcases le_total t a with h|h
    · exact p.low_mass l u0 uy y1 s0 st t1 (.inr (.inl h))
    rcases le_total a s with k|k
    · exact p.high_mass r u0 uy y1 s0 st t1 (.inr (.inr ⟨au,k⟩))
    exact (p.low_mass l u0 uy y1 s0 k a1 (.inr (.inl le_rfl))).cut_y
      (p.high_mass r u0 uy y1 p.left h t1 (.inr (.inr ⟨au,le_rfl⟩)))
  rcases le_total y a with h|h
  · exact p.low_mass l x0 xy y1 s0 st t1 (.inl h)
  rcases le_total a x with k|k
  · exact piece k xy
  exact (p.low_mass l x0 k a1 s0 st t1 (.inl le_rfl)).cut_x (piece le_rfl h)

theorem Patch.transposed (p : Patch a b L R G) : Patch a b (transposeSheet L) (transposeSheet R) (transposeSheet G) where
  left := p.left
  span := p.span
  right := p.right
  lo := by
    intro x y a b h
    exact p.lo b a (by unfold Low at *; tauto)
  hi := by
    intro x y a b h
    exact p.hi b a (by unfold High at *; tauto)

theorem Patch.sections (p : Patch a b L R G) (l : Separate 0 1 L) (r : Separate 0 1 R)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) : Bends 0 1 (G x) := by
  rcases le_total x a with h|h
  · exact (l.2 x0 x1).transfer le_rfl le_rfl
      (fun _ u v => p.lo ⟨x0,x1⟩ ⟨u,v⟩ (.inl h))
  rcases le_total b x with i|i
  · exact (r.2 x0 x1).transfer le_rfl le_rfl
      (fun _ u v => p.hi ⟨x0,x1⟩ ⟨u,v⟩ (.inl i))
  apply Bends.overlap p.span
  · exact (l.2 x0 x1).transfer le_rfl p.right
      (fun _ u v => p.lo ⟨x0,x1⟩ ⟨u,v.trans p.right⟩ (.inr (.inr ⟨i,v⟩)))
  · exact (r.2 x0 x1).transfer p.left le_rfl
      (fun _ u v => p.hi ⟨x0,x1⟩ ⟨p.left.trans u,v⟩ (.inr (.inr ⟨h,u⟩)))

theorem Patch.bend (p : Patch a b L R G) (l : Separate 0 1 L) (r : Separate 0 1 R) :
    Separate 0 1 G :=
  ⟨fun _ h i => p.transposed.sections ⟨l.2,l.1⟩ ⟨r.2,r.1⟩ h i,fun _ h i => p.sections l r h i⟩

theorem Rect.survival (h : Rect 0 1 G) : Rect 0 1 (survivalTransform G) := by
  intro x y s t x0 xy y1 s0 st t1
  exact (h (sub_nonneg.mpr y1) (sub_le_sub_left xy _) (sub_le_self _ x0)
    (sub_nonneg.mpr t1) (sub_le_sub_left st _) (sub_le_self _ s0)).refl

def sew (a b : ℝ) (L R : Sheet) : Sheet :=
  fun x y => @ite ℝ (Low a b x y) (Classical.propDecidable _) (L x y) (R x y)

theorem sew_patch (ha : 0 ≤ a) (ab : a < b) (hb : b ≤ 1)
    (agree : ∀ ⦃x y⦄, UnitPt x → UnitPt y → Low a b x y → High a b x y → L x y = R x y) :
    Patch a b L R (sew a b L R) where
  left := ha
  span := ab
  right := hb
  lo := fun _ _ _ _ h => ite_eq_left h
  hi := by
    intro x y hx hy h
    by_cases e : Low a b x y
    · exact (ite_eq_left e).trans (agree hx hy e h)
    exact ite_eq_right e

end CommonBounds
