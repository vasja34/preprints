module

public import CommonBounds.Fan
public import CommonBounds.Witness

/-! # Comparing a diagonal with two successive chords
The comparison uses no sign condition on rectangle masses of the competing function. -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {F B : Sheet} {x y z t u r : ℝ} {d k w : ℝ → ℝ}

structure Rising (B : Sheet) : Prop where
  bend : Separate 0 1 B
  mono_x : ∀ ⦃x y t⦄, 0 ≤ x → x ≤ y → y ≤ 1 → UnitPt t → B x t ≤ B y t
  mono_y : ∀ ⦃x y t⦄, 0 ≤ x → x ≤ y → y ≤ 1 → UnitPt t → B t x ≤ B t y

theorem Bends.rises {f : ℝ → ℝ} (h : Bends 0 1 f)
    (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) (cap : f x ≤ f 1) : f x ≤ f y := by
  rcases xy.eq_or_lt with e|p
  · exact e ▸ le_rfl
  have a := h x0 xy y1 le_rfl
  unfold Chord at a
  apply le_of_mul_le_mul_left _ (show 0 < 1 - x by linarith)
  linarith only [a,mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr xy)]

theorem Separate.rising_clip (h : Separate 0 1 B)
    (l : ∀ ⦃t⦄, UnitPt t → t ≤ B 1 t) (r : ∀ ⦃t⦄, UnitPt t → t ≤ B t 1) :
    Rising (clipMargins B) where
  bend := h.clip
  mono_x := by
    intro x y t x0 xy y1 ht
    apply (h.clip.1 ht.1 ht.2).rises x0 xy y1
    unfold clipMargins
    rw [min_eq_right ht.2,min_eq_left (l ht)]
    exact (min_le_left _ _).trans (min_le_right _ _)
  mono_y := by
    intro x y t x0 xy y1 ht
    apply (h.clip.2 ht.1 ht.2).rises x0 xy y1
    unfold clipMargins
    rw [min_eq_left ht.2,min_eq_left (r ht)]
    exact (min_le_left _ _).trans (min_le_left _ _)

theorem Separate.survival (h : Separate 0 1 B) : Separate 0 1 (survivalTransform B) := by
  constructor
  · intro u l j a b c ha ab bc hc
    have p := (show UnitPt u from ⟨l,j⟩).reflect
    exact Chord.reflect (h.1 p.1 p.2 (sub_nonneg.mpr hc) (sub_le_sub_left bc _)
      (sub_le_sub_left ab _) (sub_le_self _ ha))
  · intro u l j a b c ha ab bc hc
    have p := (show UnitPt u from ⟨l,j⟩).reflect
    unfold Chord survivalTransform
    have k := h.2 p.1 p.2 (sub_nonneg.mpr hc) (sub_le_sub_left bc _)
      (sub_le_sub_left ab _) (sub_le_self _ ha)
    unfold Chord at k
    linarith only [k]

theorem Rising.diag (h : Rising B) (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ 1) :
    B x x ≤ B y y :=
  (h.mono_x a b c ⟨a,b.trans c⟩).trans (h.mono_y a b c ⟨a.trans b,c⟩)

theorem Rising.two_chords (h : Rising B) (hx : 0 ≤ x) (xy : x ≤ y) (yu : y ≤ u)
    (hu : u ≤ 1) (row : x ≤ B x u) (col : x ≤ B u x) :
    (2*(u-x)-(y-x))*(y-x)*(x-B x x) ≤ (u-x)^2*(B y y - B x x) := by
  have c := h.bend.2 hx ((xy.trans yu).trans hu) hx xy yu hu
  have e := h.bend.1 (hx.trans xy) (yu.trans hu) hx xy yu hu
  have f := col.trans (h.mono_y hx xy (yu.trans hu) ⟨hx.trans (xy.trans yu),hu⟩)
  unfold Chord at c e
  have g := sub_nonneg.mpr xy
  have a : (u-y)*B x x + (y-x)*x ≤ (u-x)*B x y :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left row g) _) c
  have b : (u-y)*B x y + (y-x)*x ≤ (u-x)*B y y :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left f g) _) e
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr yu),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (xy.trans yu))]

/-- For an increasing competitor, a one-sided closedness argument suffices. -/
theorem Rising.crossing {v : ℝ} (h : Rising B) (ct : Continuous d) (v0 : 0 ≤ v)
    (z0 : v ≤ z) (z1 : z ≤ 1)
    (at0 : d v ≤ B v v)
    (step : ∀ ⦃x⦄, v ≤ x → x < z → d x ≤ B x x →
      ∃ y, x < y ∧ y ≤ z ∧ d y ≤ B y y) : d z ≤ B z z := by
  let s := {x | d x ≤ B x x}
  let T := s ∩ Icc v z
  have ha : T.Nonempty := ⟨v,at0,le_rfl,z0⟩
  have hb : BddAbove T := ⟨z,fun _ ht => ht.2.2⟩
  have ht : sSup T ≤ z := csSup_le ha (fun _ p => p.2.2)
  have hs : sSup T ∈ s := by
    have i : T ⊆ {t | d t ≤ B (sSup T) (sSup T)} := by
      intro t a
      exact le_trans a.1 (h.diag (v0.trans a.2.1) (le_csSup hb a) (ht.trans z1))
    exact closure_minimal i (isClosed_le ct continuous_const) (csSup_mem_closure ha hb)
  refine mem_of_csSup_mem_of_forall_exists_gt (s := s) hs at0 z0 ?_
  intro t a
  obtain ⟨y,b,c,e⟩ := step a.2.1 a.2.2 a.1
  exact ⟨y,e,b,c⟩

/-- If d is strictly above the competitor at x, the two chords advance
faster there than d. No differentiability of the competitor is needed. -/
theorem Rising.advance (h : Rising B) (hx : 0 < x) (xz : x < z)
    (xu : x < u) (hu : u ≤ 1) (row : x ≤ B x u) (col : x ≤ B u x)
    (dd : HasDerivAt d (2*k x) x) (level : d x + (u-x)*k x ≤ x)
    (gap : B x x < d x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ x+s ≤ z ∧ d (x+s) - d x < B (x+s) (x+s) - B x x := by
  have a : Tendsto (fun s => (u-x)^2*(s⁻¹*(d (x+s)-d x)))
      (𝓝[>] 0) (𝓝 ((u-x)^2*(2*k x))) :=
    tendsto_const_nhds.mul dd.tendsto_slope_zero_right
  have b : Tendsto (fun s => (2*(u-x)-s)*(x-B x x))
      (𝓝[>] 0) (𝓝 ((2*(u-x)-0)*(x-B x x))) :=
    ((tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul
      tendsto_const_nhds)
  have c : (u-x)^2*(2*k x) < (2*(u-x)-0)*(x-B x x) := by
    linarith only [mul_lt_mul_of_pos_left gap (sub_pos.mpr xu),
      mul_le_mul_of_nonneg_left level (sub_nonneg.mpr xu.le)]
  have ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioc 0 (min (u-x) (z-x)) :=
    eventually_mem_set.mpr (Ioc_mem_nhdsGT (lt_min (sub_pos.mpr xu) (sub_pos.mpr xz)))
  filter_upwards [ev,a.eventually_lt b c] with s hv lt
  obtain ⟨hs,p⟩ := hv
  have uy := (le_min_iff.mp p).1
  have zy := (le_min_iff.mp p).2
  refine ⟨hs,by linarith,?_⟩
  have e := h.two_chords hx.le (show x ≤ x+s by linarith) (by linarith) hu row col
  rw [add_sub_cancel_left] at e
  have t := mul_lt_mul_of_pos_right lt hs
  rw [mul_assoc, mul_right_comm s⁻¹, inv_mul_cancel₀ hs.ne', one_mul] at t
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (u-x))
  linarith only [t,e]

def Meets (B : Sheet) (r : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, 0 ≤ x → x ≤ r → x ≤ B x (w x) ∧ x ≤ B (w x) x

structure Arm (r : ℝ) (w d k : ℝ → ℝ) : Prop where
  stop : r ≤ 1
  init : d 0 = 0
  positive : ∀ ⦃x⦄, 0 < x → x ≤ r → x < w x
  bound : ∀ ⦃x⦄, 0 ≤ x → x ≤ r → w x ≤ 1
  level : ∀ ⦃x⦄, 0 ≤ x → x ≤ r → d x + (w x-x)*k x = x
  smooth : Smooth r d (fun x => 2*k x)

theorem Rising.compare {v : ℝ} (h : Rising B) (v0 : 0 ≤ v) (vz : v ≤ z) (z1 : z ≤ 1)
    (dcont : Continuous d) (start : d v ≤ B v v)
    (test : ∀ ⦃x⦄, v < x → x < z → ∃ u, x < u ∧ u ≤ 1 ∧ x ≤ B x u ∧ x ≤ B u x ∧
      HasDerivAt d (2*k x) x ∧ d x + (u-x)*k x ≤ x) : d z ≤ B z z := by
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  have g : Continuous (fun t => d t - ε) := dcont.sub continuous_const
  refine h.crossing g v0 vz z1 (by linarith) ?_
  intro x vx xz le
  rcases le.eq_or_lt with e|l
  · have xp : v < x := by
      rcases vx.eq_or_lt with t|t
      · subst x; linarith
      exact t
    obtain ⟨u,i,j,a,b,c,q⟩ := test xp xz
    obtain ⟨s,hs,yz,m⟩ := (h.advance (v0.trans_lt xp) xz i j a b c q (by linarith)).exists
    exact ⟨x+s,by linarith,yz,by linarith⟩
  have q : ∀ᶠ y in 𝓝[>] x, d y - ε < B x x :=
    (tendsto_nhdsWithin_of_tendsto_nhds (g.tendsto x)).eventually_lt tendsto_const_nhds l
  obtain ⟨y,m,n⟩ := (q.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT xz))).exists
  exact ⟨y,n.1,n.2,m.le.trans (h.diag (v0.trans vx) n.1.le (n.2.trans z1))⟩

theorem Arm.compare (p : Arm r w d k) (h : Rising B) (origin : 0 ≤ B 0 0)
    (contact : Meets B r w) (z0 : 0 ≤ z) (zr : z ≤ r) : d z ≤ B z z := by
  refine h.compare (k := k) le_rfl z0 (zr.trans p.stop) p.smooth.1 (p.init.le.trans origin) ?_
  intro x xp xz
  have xr := xz.trans_le zr
  obtain ⟨a,b⟩ := contact xp.le xr.le
  exact ⟨w x,p.positive xp xr.le,p.bound xp.le xr.le,a,b,p.smooth.2 xp xr,
    (p.level xp.le xr.le).le⟩

theorem Meets.flip (m : Meets B r w) : Meets (transposeSheet B) r w := by
  intro x a b
  exact (m a b).symm

theorem Rising.flip (a : Rising B) : Rising (transposeSheet B) :=
  ⟨⟨a.bend.2,a.bend.1⟩,a.mono_y,a.mono_x⟩

theorem Arm.row (p : Arm r w d k) (h : Rising B) (origin : 0 ≤ B 0 0)
    (contact : Meets B r w) (x0 : 0 ≤ x) (xr : x ≤ r) (xy : x ≤ y) (y1 : y ≤ 1) :
    clipMargins (affineSheet d k) x y ≤ B x y := by
  have i := p.compare h origin contact x0 xr
  have c := (contact x0 xr).1
  unfold clipMargins
  rw [min_eq_left xy,fan_order xy]
  rcases x0.eq_or_lt with e|a
  · subst x
    exact (min_le_left _ _).trans (origin.trans (h.mono_y le_rfl xy y1 zero_pt))
  have hx := p.positive a xr
  have j := p.bound x0 xr
  rcases le_total (w x) y with l|l
  · exact (min_le_left _ _).trans (c.trans (h.mono_y (x0.trans hx.le) l y1 ⟨x0,xr.trans p.stop⟩))
  apply (min_le_right _ _).trans
  have g := h.bend.2 x0 (xr.trans p.stop) x0 xy l j
  unfold Chord at g
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx)
  linarith only [g, mul_le_mul_of_nonneg_left i (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left c (sub_nonneg.mpr xy),
    congrArg (fun u => (y-x)*u) (p.level x0 xr)]

theorem clip_fan_sym (d k : ℝ → ℝ) (x y : ℝ) :
    clipMargins (affineSheet d k) x y = clipMargins (affineSheet d k) y x := by
  unfold clipMargins
  rw [min_comm x,fan_sym]

theorem Arm.outer (p : Arm r w d k) (h : Rising B) (origin : 0 ≤ B 0 0)
    (contact : Meets B r w) (hx : UnitPt x) (hy : UnitPt y) (edge : x ≤ r ∨ y ≤ r) :
    clipMargins (affineSheet d k) x y ≤ B x y := by
  rcases le_total x y with l|l
  · exact p.row h origin contact hx.1 (edge.elim id (l.trans ·)) l hy.2
  rw [clip_fan_sym]
  exact p.row h.flip origin contact.flip hy.1 (edge.elim (l.trans ·) id) l hx.2

theorem Covers.clip {q : ℝ → ℝ} (c : Covers (BelowDiag q) B) :
    Covers (BelowDiag q) (clipMargins B) := by
  intro F f x y a b
  exact le_min (le_min (f.1.le_x a b) (f.1.le_y a b)) (c f a b)

theorem Covers.rises {q : ℝ → ℝ} (c : Covers (BelowDiag q) B)
    (f : BelowDiag q F) (s : Separate 0 1 B) : Rising (clipMargins B) := by
  apply s.rising_clip
  · intro t a
    simpa only [f.1.oneLeft a] using c f one_pt a
  · intro t a
    simpa only [f.1.oneRight a] using c f a one_pt

end CommonBounds
