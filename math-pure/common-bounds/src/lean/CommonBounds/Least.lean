module

public import CommonBounds.Contact

/-! # The matched construction is the least separately concave majorant -/

@[expose] public section
noncomputable section
namespace CommonBounds

def LeastSeparate (P : Sheet → Prop) (G : Sheet) : Prop :=
  Separate 0 1 G ∧ Covers P G ∧ ∀ ⦃B⦄, Separate 0 1 B → Covers P B →
    ∀ ⦃x y⦄, UnitPt x → UnitPt y → G x y ≤ B x y

variable {a b m K c x y : ℝ} {G B : Sheet} {δ w d k p w' d' k' p' : ℝ → ℝ}

theorem Wing.tests (h : Wing a b K c w d k p)
    (eq : ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ a ∨ y ≤ a → G x y = clipMargins (affineSheet d k) x y) :
    Tests G w a 0 := by
  intro t l r
  have u := h.up l r
  have z := h.across l r
  have i : UnitPt t := ⟨l,u.trans (z.trans h.stop)⟩
  have j : UnitPt (w t) := ⟨l.trans u,z.trans h.stop⟩
  change t ≤ G t (w t) + 0 ∧ t ≤ G (w t) t + 0
  rw [eq i j (.inl r),eq j i (.inr r),clip_fan_sym d k (w t) t,h.diagonal l r u le_rfl]
  simp

theorem Patch.reverse_edge (q : Patch a b (clipMargins (affineSheet d k)) (survivalTransform (clipMargins (affineSheet d' k'))) G)
    (hx : UnitPt x) (hy : UnitPt y) (e : x ≤ 1-b ∨ y ≤ 1-b) :
    survivalTransform G x y = clipMargins (affineSheet d' k') x y := by
  have t : High a b (1-x) (1-y) := by unfold High; grind
  unfold survivalTransform
  rw [q.hi hx.reflect hy.reflect t]
  unfold survivalTransform
  rw [sub_sub_cancel,sub_sub_cancel]
  ring

theorem Wing.covers (h : Wing a b K c w d k p)
    (j : Wing (1-b) (1-a) K c w' d' k' p')
    (l : Gate δ w a b m) (r : Gate (reflectedCeiling δ) w' (1-b) (1-a) (1-m)) :
    Covers (BelowDiag δ) (joinedSheet a b d k d' k') := by
  have q := h.patch j
  have t := (l.iff_tests r (h.shaped j).toCopula 0).mpr
    ⟨h.tests (fun _ _ hx hy e => q.lo hx hy (e.imp_right Or.inl)), j.tests (fun _ _ => q.reverse_edge)⟩
  intro F f x y hx hy
  simpa only [add_zero] using t f hx hy

theorem Wing.min_outer (h : Wing a b K c w d k p) (l : Gate δ w a b m)
    (f : Separate 0 1 B) (g : Covers (BelowDiag δ) B)
    (hx : UnitPt x) (hy : UnitPt y) (e : x ≤ a ∨ y ≤ a) :
    clipMargins (affineSheet d k) x y ≤ B x y := by
  obtain ⟨C,i⟩ := l.nonempty
  have z := (i.1.nonneg zero_pt zero_pt).trans (g.clip i zero_pt zero_pt)
  exact (h.along.outer (g.rises i f) z (l.meets g.clip) hx hy e).trans (min_le_right _ _)

theorem Wing.least_separate (h : Wing a b K c w d k p)
    (j : Wing (1-b) (1-a) K c w' d' k' p')
    (l : Gate δ w a b m) (r : Gate (reflectedCeiling δ) w' (1-b) (1-a) (1-m)) :
    LeastSeparate (BelowDiag δ) (joinedSheet a b d k d' k') := by
  refine ⟨(h.shaped j).bend,h.covers j l r,?_⟩
  intro B f g x y hx hy
  have q := h.patch j
  have left : ∀ ⦃u v⦄, UnitPt u → UnitPt v → u ≤ a ∨ v ≤ a →
      joinedSheet a b d k d' k' u v ≤ B u v := by
    intro u v hu hv e
    rw [q.lo hu hv (e.imp_right Or.inl)]
    exact h.min_outer l f g hu hv e
  have right : ∀ ⦃u v⦄, UnitPt u → UnitPt v → b ≤ u ∨ b ≤ v →
      joinedSheet a b d k d' k' u v ≤ B u v := by
    intro u v hu hv e
    have t := j.min_outer r f.survival g.survival hu.reflect hv.reflect
      (e.imp (sub_le_sub_left · 1) (sub_le_sub_left · 1))
    rw [q.hi hu hv (e.imp_right Or.inl)]
    unfold survivalTransform at *
    rw [sub_sub_cancel,sub_sub_cancel] at t
    linarith
  by_cases o : x ≤ a ∨ y ≤ a
  · exact left hx hy o
  by_cases s : b ≤ x ∨ b ≤ y
  · exact right hx hy s
  push Not at o s
  have i := h.width.le
  have u : UnitPt a := ⟨h.start,i.trans h.stop⟩
  have v : UnitPt b := ⟨h.start.trans i,h.stop⟩
  have eq : ∀ ⦃z t⦄, a ≤ z → z ≤ b → a ≤ t → t ≤ b →
      joinedSheet a b d k d' k' z t = tile a b K c z t := by
    intro z t az zb at' tb
    rw [q.lo ⟨h.start.trans az,zb.trans h.stop⟩ ⟨h.start.trans at',tb.trans h.stop⟩
      (.inr (.inr ⟨zb,tb⟩)),h.on_tile az zb at' tb]
  rw [eq o.1.le s.1.le o.2.le s.2.le]
  refine tile_lower f h.start h.width h.stop ?_ ?_ ?_ ?_ o.1.le s.1.le o.2.le s.2.le
  · rw [← eq le_rfl i le_rfl i]
    exact left u u (.inl le_rfl)
  · rw [← eq i le_rfl le_rfl i]
    exact left v u (.inr le_rfl)
  · rw [← eq le_rfl i i le_rfl]
    exact left u v (.inl le_rfl)
  · rw [← eq i le_rfl i le_rfl]
    exact right v v (.inl le_rfl)

theorem Wing.least (h : Wing a b K c w d k p)
    (j : Wing (1-b) (1-a) K c w' d' k' p')
    (l : Gate δ w a b m) (r : Gate (reflectedCeiling δ) w' (1-b) (1-a) (1-m)) :
    LeastBound (BelowDiag δ) (joinedSheet a b d k d' k') := by
  have t := h.least_separate j l r
  exact ⟨h.shaped j,t.2.1,fun _ s => t.2.2 s.bend⟩

end CommonBounds
