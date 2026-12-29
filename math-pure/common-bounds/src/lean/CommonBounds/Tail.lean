module

public import CommonBounds.Alternate

/-! # Tail data and the global extension from a scalar modulus -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

structure Family (P : Sheet → Prop) : Prop where
  exists_input : ∃ F, P F
  laws : ∀ ⦃F⦄, P F → Copula F

/-- Shape laws for the prescribed function on every bounded positive square. -/
structure TailData (L : Sheet) : Prop where
  surface : ∀ ⦃r⦄, 0 ≤ r → Surface r L
  cap : ∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → L x y ≤ min x y
  scale : ∀ ⦃s x y⦄, 0 < s → 0 ≤ x → 0 ≤ y → L (s*x) (s*y) = s*L x y

def HasTail (F L : Sheet) : Prop :=
  ∀ ⦃x y⦄, 0 < x → 0 < y →
    Tendsto (fun s : ℝ => F (s*x) (s*y)/s) (𝓝[>] 0) (𝓝 (L x y))

/-- The neighborhood comes before the choice of member. -/
def RayBelow (P : Sheet → Prop) (L : Sheet) : Prop :=
  ∀ ⦃x y ε⦄, 0 < x → 0 < y → 0 < ε →
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ ⦃F⦄, P F → F (s*x) (s*y) ≤ s*(L x y + ε)

structure Modulus (r : ℝ → ℝ) : Prop where
  pos : ∀ ⦃x⦄, UnitPt x → 0 ≤ r x
  inc : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → y ≤ 1 → r x ≤ r y
  bend : Bends 0 1 r
  endpt : 1 ≤ r 1
  small : Tendsto r (𝓝[>] 0) (𝓝 0)

def cushioned (L : Sheet) (r : ℝ → ℝ) : Sheet := fun x y => L x y + x*r y + y*r x
def tailExtension (L : Sheet) (r : ℝ → ℝ) := clipMargins (cushioned L r)

variable {P : Sheet → Prop} {F L : Sheet} {s x y z : ℝ} {r : ℝ → ℝ}

theorem ray_unit (x0 : 0 < x) : ∀ᶠ s : ℝ in 𝓝[>] 0, UnitPt (s*x) := by
  apply (eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_div_pos.mpr x0))).mono
  intro t a
  exact ⟨mul_nonneg a.1.le x0.le,((lt_div_iff₀ x0).mp a.2).le⟩

theorem tail_necessary (f : Covers P F) (g : HasTail F L) : RayBelow P L := by
  intro a b e i j h
  have m := (g i j).eventually_lt tendsto_const_nhds (lt_add_of_pos_right (L a b) h)
  filter_upwards [m,ray_unit i,ray_unit j,self_mem_nhdsWithin] with s t u v p
  intro C c
  exact (f c u v).trans ((div_lt_iff₀' (show 0 < s from p)).mp t).le

theorem TailData.nonneg (l : TailData L) (i : 0 ≤ x) (j : 0 ≤ y) : 0 ≤ L x y :=
  (l.surface (i.trans (le_max_left x y))).pos i (le_max_left _ _) j (le_max_right _ _)

theorem TailData.basics (l : TailData L) : Surface 1 L := l.surface zero_le_one

theorem fill_surface (l : TailData L) (m : Modulus r) : Surface 1 (cushioned L r) where
  pos := by
    intro x y x0 x1 y0 y1
    exact add_nonneg (add_nonneg (l.nonneg x0 y0) (mul_nonneg x0 (m.pos ⟨y0,y1⟩)))
      (mul_nonneg y0 (m.pos ⟨x0,x1⟩))
  mono_x := by
    intro a b u i j k v w
    exact add_le_add (add_le_add (l.basics.mono_x i j k v w)
      (mul_le_mul_of_nonneg_right j (m.pos ⟨v,w⟩))) (mul_le_mul_of_nonneg_left (m.inc i j k) v)
  mono_y := by
    intro a b u i j k v w
    exact add_le_add (add_le_add (l.basics.mono_y i j k v w)
      (mul_le_mul_of_nonneg_left (m.inc i j k) v)) (mul_le_mul_of_nonneg_right j (m.pos ⟨v,w⟩))
  bend := by
    constructor
    · intro u v w a b d i j k z
      have h := l.basics.bend.1 v w i j k z
      have g := m.bend i j k z
      unfold Chord cushioned at *
      linarith only [h,mul_le_mul_of_nonneg_left g v]
    intro u v w a b d i j k z
    have h := l.basics.bend.2 v w i j k z
    have g := m.bend i j k z
    unfold Chord cushioned at *
    linarith only [h,mul_le_mul_of_nonneg_left g v]
  rect := by
    intro a b u v i j k t h e
    have z := l.basics.rect i j k t h e
    unfold Mass cushioned at *
    linarith only [z, mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr (m.inc t h e)),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (m.inc i j k))]

theorem fill_shaped (l : TailData L) (m : Modulus r) : Shaped (tailExtension L r) := by
  apply (fill_surface l m).shaped
  · intro t i
    unfold cushioned
    linarith only [l.nonneg i.1 zero_le_one,m.pos i,mul_le_mul_of_nonneg_left m.endpt i.1]
  intro t i
  unfold cushioned
  linarith only [l.nonneg zero_le_one i.1,m.pos i,mul_le_mul_of_nonneg_left m.endpt i.1]

theorem base_le_fill (l : TailData L) (m : Modulus r) (hx : UnitPt x) (hy : UnitPt y) :
    L x y ≤ tailExtension L r x y :=
  le_min (l.cap hx.1 hy.1) ((le_add_of_nonneg_right (mul_nonneg hx.1 (m.pos hy))).trans
    (le_add_of_nonneg_right (mul_nonneg hy.1 (m.pos hx))))

theorem down_ray (i : 0 < x) : Tendsto (fun s : ℝ => s*x) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun s : ℝ => s*x) (𝓝 0) (𝓝 (0*x)) := tendsto_id.mul_const x
    rw [zero_mul] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_pos hs i

theorem tail_squeeze (l : TailData L) (m : Modulus r) (a : Under L F)
    (b : Under F (cushioned L r)) : HasTail F L := by
  intro u v i j
  have c : Tendsto (fun s : ℝ => L u v + u*r (s*v) + v*r (s*u)) (𝓝[>] 0) (𝓝 (L u v)) := by
    simpa using (tendsto_const_nhds (x := L u v) |>.add
      ((m.small.comp (down_ray j)).const_mul u)).add ((m.small.comp (down_ray i)).const_mul v)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
  · filter_upwards [ray_unit i,ray_unit j,self_mem_nhdsWithin] with s h k p
    rw [le_div_iff₀' (show 0 < s from p),← l.scale p i.le j.le]
    exact a h k
  filter_upwards [ray_unit i,ray_unit j,self_mem_nhdsWithin] with s h k p
  rw [div_le_iff₀' (show 0 < s from p)]
  have e := b h k
  unfold cushioned at e
  rw [l.scale p i.le j.le] at e
  linarith only [e]

theorem tail_fill (l : TailData L) (m : Modulus r) : HasTail (tailExtension L r) L :=
  tail_squeeze l m (fun _ _ i j => base_le_fill l m i j) (fun _ _ _ _ => min_le_right _ _)

def Controls (P : Sheet → Prop) (L : Sheet) (r : ℝ → ℝ) : Prop :=
  ∀ ⦃F⦄, P F → ∀ ⦃u v⦄, 0 ≤ v → v ≤ u → u ≤ 1 →
    F u v ≤ L u v + u*r v ∧ F v u ≤ L v u + u*r v

theorem fill_covers (p : Family P) (m : Modulus r) (h : Controls P L r) :
    Covers P (tailExtension L r) := by
  intro C f x y a b
  have c := p.laws f
  apply le_min (le_min (c.le_x a b) (c.le_y a b))
  unfold cushioned
  rcases le_total y x with e|e
  · exact (h f b.1 e a.2).1.trans (le_add_of_nonneg_right (mul_nonneg b.1 (m.pos a)))
  linarith only [(h f a.1 e b.2).2,mul_nonneg a.1 (m.pos b)]

end CommonBounds
