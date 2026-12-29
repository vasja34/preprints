module

public import CommonBounds.Glue

/-! # A central square from two matched edges -/

@[expose] public section
noncomputable section
namespace CommonBounds

def tile (a b K c : ℝ) : Sheet := fun x y =>
  a - (b-a)*K + K*((x-a)+(y-a)) + c*(x-a)*(y-a)

variable {x y s t a b K c : ℝ} {d k w p : ℝ → ℝ} {G B : Sheet}

theorem tile_sym (a b K c x y : ℝ) : tile a b K c x y = tile a b K c y x := by
  unfold tile
  ring

theorem tile_reflect (e : c*(b-a) = 1-2*K) (x y : ℝ) :
    tile a b K c x y = survivalTransform (tile (1-b) (1-a) K c) x y := by
  unfold survivalTransform tile
  linear_combination (x+y-a-b)*e

theorem tile_cap (e : c*(b-a) = 1-2*K) (kp : 0 ≤ K) (cp : 0 ≤ c)
    (ax : a ≤ x) (yb : y ≤ b) : tile a b K c x y ≤ x := by
  have i := mul_nonneg (add_nonneg kp (mul_nonneg cp (sub_nonneg.mpr ax))) (sub_nonneg.mpr yb)
  unfold tile
  linarith only [i, mul_nonneg kp (sub_nonneg.mpr ax),congrArg (fun z => z*(x-a)) e]

theorem Bends.affine {f : ℝ → ℝ} (h : Bends 0 1 f)
    (a0 : 0 ≤ a) (ax : a ≤ x) (xb : x ≤ b) (b1 : b ≤ 1) (ab : a < b)
    {g : ℝ → ℝ} (eq : (b-x)*g a + (x-a)*g b = (b-a)*g x)
    (l : g a ≤ f a) (r : g b ≤ f b) : g x ≤ f x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  rw [← eq]
  exact (add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr xb))
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr ax))).trans (h a0 ax xb b1)

theorem tile_lower (h : Separate 0 1 B) (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1)
    (aa : tile a b K c a a ≤ B a a) (ba : tile a b K c b a ≤ B b a)
    (ac : tile a b K c a b ≤ B a b) (bb : tile a b K c b b ≤ B b b)
    (ax : a ≤ x) (xb : x ≤ b) (ay : a ≤ y) (yb : y ≤ b) :
    tile a b K c x y ≤ B x y := by
  apply (h.2 (a0.trans ax) (xb.trans b1)).affine a0 ay yb b1 ab (g := tile a b K c x)
  · unfold tile; ring
  · exact (h.1 a0 (ab.le.trans b1)).affine a0 ax xb b1 ab (g := fun u => tile a b K c u a)
      (by unfold tile; ring) aa ba
  · exact (h.1 (a0.trans ab.le) b1).affine a0 ax xb b1 ab (g := fun u => tile a b K c u b)
      (by unfold tile; ring) ac bb

/-- The two different diagonal constraints use the same K and c. -/
structure Wing (a b K c : ℝ) (w d k p : ℝ → ℝ) : Prop where
  start : 0 ≤ a
  width : a < b
  stop : b ≤ 1
  k0 : 0 ≤ K
  c0 : 0 ≤ c
  matchSlope : c*(b-a) = 1-2*K
  along : Arm a w d k
  up : ∀ ⦃x⦄, 0 ≤ x → x ≤ a → x ≤ w x
  across : ∀ ⦃x⦄, 0 ≤ x → x ≤ a → w x ≤ b
  shape : Profile 1 d k p
  extendK : ∀ ⦃x⦄, a ≤ x → x ≤ b → k x = K+c*(x-a)
  extendD : ∀ ⦃x⦄, a ≤ x → x ≤ b → d x = a-(b-a)*K+2*K*(x-a)+c*(x-a)^2

theorem Wing.diagonal (h : Wing a b K c w d k p) (x0 : 0 ≤ x) (xa : x ≤ a)
    (xy : x ≤ y) (wy : w x ≤ y) : clipMargins (affineSheet d k) x y = x := by
  unfold clipMargins
  rw [min_eq_left xy, fan_order xy]
  apply min_eq_left
  have q := h.shape.pos x0 (xa.trans (h.width.le.trans h.stop))
  linarith only [h.along.level x0 xa,mul_le_mul_of_nonneg_right wy q]

theorem Wing.on_tile (h : Wing a b K c w d k p)
    (ax : a ≤ x) (xb : x ≤ b) (ay : a ≤ y) (yb : y ≤ b) :
    clipMargins (affineSheet d k) x y = tile a b K c x y := by
  have aux : ∀ ⦃s t⦄, a ≤ s → s ≤ t → t ≤ b → clipMargins (affineSheet d k) s t = tile a b K c s t := by
    intro s t l i j
    unfold clipMargins
    rw [min_eq_left i,fan_order i,h.extendK l (i.trans j),h.extendD l (i.trans j)]
    convert min_eq_right (tile_cap h.matchSlope h.k0 h.c0 l j) using 2
    unfold tile
    ring
  rcases le_total x y with e|e
  · exact aux ax e yb
  rw [clip_fan_sym, tile_sym]
  exact aux ay e xb

theorem Wing.zero (h : Wing a b K c w d k p) (hy : UnitPt y) :
    clipMargins (affineSheet d k) 0 y = 0 := by
  unfold clipMargins
  rw [min_eq_left hy.1,min_eq_left (h.shape.surface.pos le_rfl zero_le_one hy.1 hy.2)]

variable {d' k' w' p' : ℝ → ℝ}

def joinedSheet (a b : ℝ) (d k d' k' : ℝ → ℝ) : Sheet :=
  sew a b (clipMargins (affineSheet d k)) (survivalTransform (clipMargins (affineSheet d' k')))

theorem roof_sym (a b : ℝ) (d k d' k' : ℝ → ℝ) (x y : ℝ) :
    joinedSheet a b d k d' k' x y = joinedSheet a b d k d' k' y x := by
  unfold joinedSheet sew survivalTransform
  have e : Low a b x y ↔ Low a b y x := by unfold Low; tauto
  rw [clip_fan_sym d k x y,clip_fan_sym d' k' (1-x) (1-y),add_comm x y]
  split <;> split <;> first | rfl | tauto

theorem Wing.cross (h : Wing a b K c w d k p)
    (j : Wing (1-b) (1-a) K c w' d' k' p')
    (hx : UnitPt x) (hy : UnitPt y) (xa : x ≤ a) (by' : b ≤ y) :
    clipMargins (affineSheet d k) x y = survivalTransform (clipMargins (affineSheet d' k')) x y := by
  have xy := xa.trans (h.width.le.trans by')
  unfold survivalTransform
  rw [h.diagonal hx.1 xa xy ((h.across hx.1 xa).trans by'),clip_fan_sym d' k',
    j.diagonal hy.reflect.1 (sub_le_sub_left by' _) (sub_le_sub_left xy _)
      ((j.across hy.reflect.1 (sub_le_sub_left by' _)).trans (sub_le_sub_left xa _))]
  ring

theorem Wing.patch (h : Wing a b K c w d k p)
    (j : Wing (1-b) (1-a) K c w' d' k' p') :
    Patch a b (clipMargins (affineSheet d k)) (survivalTransform (clipMargins (affineSheet d' k'))) (joinedSheet a b d k d' k') := by
  apply sew_patch h.start h.width h.stop
  intro x y hx hy l r
  rcases show (x ≤ a ∧ b ≤ y) ∨ (y ≤ a ∧ b ≤ x) ∨ (a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b) by
    unfold Low at l; unfold High at r
    have ab := h.width
    grind
    with v|v|⟨ax,xb,ay,yb⟩
  · exact h.cross j hx hy v.1 v.2
  · rw [clip_fan_sym,show survivalTransform (clipMargins (affineSheet d' k')) x y = survivalTransform (clipMargins (affineSheet d' k')) y x by
      unfold survivalTransform; rw [add_comm x,clip_fan_sym]]
    exact h.cross j hy hx v.1 v.2
  rw [h.on_tile ax xb ay yb,tile_reflect h.matchSlope]
  unfold survivalTransform
  rw [j.on_tile (sub_le_sub_left xb _) (sub_le_sub_left ax _) (sub_le_sub_left yb _)
    (sub_le_sub_left ay _)]

theorem Wing.shaped (h : Wing a b K c w d k p)
    (j : Wing (1-b) (1-a) K c w' d' k' p') : Shaped (joinedSheet a b d k d' k') := by
  have g := h.patch j
  have l := h.shape.surface
  have r := j.shape.surface
  have zero : ∀ ⦃x⦄, UnitPt x → joinedSheet a b d k d' k' 0 x = 0 := by
    intro x hx
    rw [g.lo zero_pt hx (.inl h.start),h.zero hx]
  have one : ∀ ⦃x⦄, UnitPt x → joinedSheet a b d k d' k' 1 x = x := by
    intro x hx
    rw [g.hi one_pt hx (.inl h.stop)]
    unfold survivalTransform
    rw [sub_self,j.zero hx.reflect]
    ring
  refine ⟨⟨zero,?_,one,?_,g.rect l.clip_rect r.clip_rect.survival⟩,
    g.bend l.bend.clip r.bend.clip.survival⟩
  · intro x hx
    rw [roof_sym,zero hx]
  · intro x hx
    rw [roof_sym,one hx]

end CommonBounds
