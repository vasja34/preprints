module

public import CommonBounds.Extension

/-! # Matching polynomial changes at the original joins, including the clipped corners -/

@[expose] public section
noncomputable section
namespace CommonBounds
namespace Pulse

def lower (p : Pulse) := clipMargins (affineSheet p.level p.slope)
def shift (p : Pulse) (x y : ℝ) :=
  p.height + p.tilt*((x-3/8)+(y-3/8)) + p.rate*(x-3/8)*(y-3/8)
def law (p q : Pulse) := joinedSheet (3/8) (5/8) p.level p.slope q.level q.slope

structure Match (p q : Pulse) : Prop where
  lo : p.Valid
  hi : q.Valid
  mixed : p.rate = q.rate
  linear : p.tilt + q.tilt + p.rate/4 = 0
  corner : p.height + p.tilt/4 = q.height + q.tilt/4

variable {p q : Pulse} {x y : ℝ}

theorem Match.swap (h : p.Match q) : q.Match p :=
  ⟨h.hi,h.lo,h.mixed.symm,by rw [← h.mixed,add_comm q.tilt]; exact h.linear,h.corner.symm⟩

theorem Valid.touches (g : p.Valid) (i : UnitPt x) (a : x ≤ 3/8) (j : quadraticContact x ≤ y) :
    p.lower x y = x := by
  have u := reach_up i.1 a
  unfold lower clipMargins
  rw [min_eq_left (u.trans j),fan_order (u.trans j)]
  apply min_eq_left
  have z : 0 ≤ p.extraD x + (quadraticContact x-x)*p.extraK x := by
    rcases le_total x p.start with l|l
    · rw [(before l).1,(before l).2]; simp
    have t := g.at_contact l a
    rcases (g.base.trans l).eq_or_lt with d|d
    · subst x
      rw [show quadraticContact (1/4) = 1/2 by rw [quadraticContact,ite_eq_left le_rfl,sqrt_quarter]]
      linarith
    rw [quadraticContact,ite_eq_right d.not_ge]
    linarith
  have b := mul_le_mul_of_nonneg_right (sub_le_sub_right j x) (g.profile.pos i.1 i.2)
  apply le_trans _ (add_le_add_right b (p.level x))
  unfold level slope
  linarith only [z,q_arm.level i.1 a]

theorem Valid.raw (g : p.Valid) (i : InCore x) (j : InCore y) :
    affineSheet p.level p.slope x y = quadraticBound x y + p.shift x y := by
  have t : ∀ ⦃v u : ℝ⦄, InCore v → InCore u → v ≤ u →
      affineSheet p.level p.slope v u = quadraticBound v u + p.shift v u := by
    intro v u a b w
    rw [fan_order w,global_centre a.1 a.2 b.1 b.2]
    unfold level slope
    rw [q_wing.extendD a.1 a.2,q_wing.extendK a.1 a.2,(g.after a.1).1,(g.after a.1).2]
    unfold afterD afterK tile shift
    ring
  rcases le_total x y with d|d
  · exact t i j d
  rw [fan_sym,t j i d,global_sym y x]
  unfold shift
  ring

theorem Valid.tile (g : p.Valid) (i : InCore x) (j : InCore y) :
    p.lower x y = min (min x y) (quadraticBound x y + p.shift x y) := by
  rw [lower,clipMargins,g.raw i j]

theorem Match.shift_eq (h : p.Match q) (x y : ℝ) : p.shift x y = q.shift (1-x) (1-y) := by
  unfold shift
  linear_combination h.corner + (x+y-1)*h.linear + (5/8-x)*(5/8-y)*h.mixed

theorem Match.overlap (h : p.Match q) (i : InCore x) (j : InCore y) :
    p.lower x y = survivalTransform q.lower x y := by
  rw [h.lo.tile i j,h.shift_eq,global_reflected i.unit j.unit]
  unfold survivalTransform
  rw [h.hi.tile i.reflect j.reflect]
  rcases le_total x y with e|e
  · rw [min_eq_left e,min_eq_right (sub_le_sub_left e 1)]
    simp only [min_def]; split <;> split <;> linarith
  rw [min_eq_right e,min_eq_left (sub_le_sub_left e 1)]
  simp only [min_def]; split <;> split <;> linarith

theorem Match.cross (h : p.Match q) (i : UnitPt x) (j : UnitPt y) (l : x ≤ 3/8) (u : 5/8 ≤ y) :
    p.lower x y = survivalTransform q.lower x y := by
  rw [h.lo.touches i l ((reach_top l).trans u),survivalTransform]
  have v : 1-y ≤ 3/8 := by linarith
  have w : 5/8 ≤ 1-x := by linarith
  unfold lower
  rw [clip_fan_sym q.level q.slope]
  rw [← lower,h.hi.touches j.reflect v ((reach_top v).trans w)]
  ring

theorem Match.patch (h : p.Match q) :
    Patch (3/8) (5/8) p.lower (survivalTransform q.lower) (p.law q) := by
  apply sew_patch (by norm_num) (by norm_num) (by norm_num)
  intro x y i j l r
  rcases show (x ≤ 3/8 ∧ 5/8 ≤ y) ∨ (y ≤ 3/8 ∧ 5/8 ≤ x) ∨ (InCore x ∧ InCore y) by
    unfold Low at l; unfold High at r
    unfold InCore
    grind
    with v|v|v
  · exact h.cross i j v.1 v.2
  · rw [show p.lower x y = p.lower y x from clip_fan_sym _ _ _ _,
      show survivalTransform q.lower x y = survivalTransform q.lower y x by
        unfold survivalTransform lower; rw [add_comm x,clip_fan_sym]]
    exact h.cross j i v.1 v.2
  exact h.overlap v.1 v.2

theorem Valid.zero (g : p.Valid) (i : UnitPt x) : p.lower 0 x = 0 := by
  unfold lower clipMargins
  rw [min_eq_left i.1,min_eq_left (g.profile.surface.pos le_rfl zero_le_one i.1 i.2)]

theorem law_sym (p q : Pulse) (x y : ℝ) : p.law q x y = p.law q y x := roof_sym _ _ _ _ _ _ _ _

theorem Match.shaped (h : p.Match q) : Shaped (p.law q) := by
  have l := h.lo.profile.surface
  have r := h.hi.profile.surface
  have zero : ∀ ⦃x⦄, UnitPt x → p.law q 0 x = 0 := by
    intro x i
    rw [h.patch.lo zero_pt i (.inl (by norm_num)),h.lo.zero i]
  have one : ∀ ⦃x⦄, UnitPt x → p.law q 1 x = x := by
    intro x i
    rw [h.patch.hi one_pt i (.inl (by norm_num)),survivalTransform,sub_self,h.hi.zero i.reflect]
    ring
  refine ⟨⟨zero,?_,one,?_,h.patch.rect l.clip_rect r.clip_rect.survival⟩,
    h.patch.bend l.bend.clip r.bend.clip.survival⟩
  · intro x i
    rw [law_sym,zero i]
  · intro x i
    rw [law_sym,one i]

theorem Valid.tests (g : p.Valid) {F : Sheet}
    (k : ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ 3/8 ∨ y ≤ 3/8 → F x y = p.lower x y) :
    Tests F quadraticContact (3/8) 0 := by
  intro x l r
  obtain ⟨i,j⟩ := quad_gate.unit l r
  change x ≤ F x (quadraticContact x) + 0 ∧ x ≤ F (quadraticContact x) x + 0
  rw [k i j (.inl r),k j i (.inr r),
    show p.lower (quadraticContact x) x = p.lower x (quadraticContact x) from clip_fan_sym _ _ _ _,
    g.touches i r le_rfl]
  simp

theorem Match.covers (h : p.Match q) : SquareCover (p.law q) := by
  have a := (quad_gate.iff_tests quad_reverse h.shaped.toCopula 0)
  rw [show (1:ℝ)-5/8=3/8 by norm_num] at a
  have u : Tests (survivalTransform (p.law q)) quadraticContact (3/8) 0 := by
    apply h.hi.tests
    intro x y i j t
    exact h.patch.reverse_edge i j (by rw [show (1:ℝ)-5/8=3/8 by norm_num]; exact t)
  have z := a.mpr ⟨h.lo.tests (fun _ _ i j v => h.patch.lo i j (v.imp_right Or.inl)),u⟩
  refine ⟨h.shaped,?_⟩
  intro F f x y i j
  simpa only [add_zero] using z f i j

theorem Match.reverse (h : p.Match q) (i : UnitPt x) (j : UnitPt y) :
    excess (p.law q) x y = excess (q.law p) (1-x) (1-y) := by
  rw [← excess_reflect i j]
  unfold excess
  congr 1
  by_cases d : Low (3/8) (5/8) (1-x) (1-y)
  · rw [h.swap.patch.lo i.reflect j.reflect d,survivalTransform,sub_sub_cancel,sub_sub_cancel,
      h.patch.hi i j (by unfold Low at d; unfold High; grind),survivalTransform]
    ring
  rw [h.swap.patch.hi i.reflect j.reflect (by unfold Low at d; unfold High; grind)]
  unfold survivalTransform
  rw [sub_sub_cancel,sub_sub_cancel,h.patch.lo i j (by unfold Low at d ⊢; grind)]

theorem Match.core (h : p.Match q) (i : InCore x) (j : InCore y) :
    p.law q x y = min (min x y) (quadraticBound x y + p.shift x y) := by
  rw [h.patch.lo i.unit j.unit (.inr (.inr ⟨i.2,j.2⟩)),h.lo.tile i j]

theorem Match.core_cost (h : p.Match q) (i : InCore x) (j : InCore y) :
    excess (p.law q) x y ≤ p.shift x y := by
  unfold excess
  rw [h.core i j]
  exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact min_le_right _ _)

theorem Match.law_low (h : p.Match q) (i : UnitPt x) (j : UnitPt y)
    (a : x ≤ 3/8) (d : x ≤ y) :
    p.law q x y = min x (quadraticLevel x+(y-x)*quadraticSlope x+p.extraD x+(y-x)*p.extraK x) := by
  rw [h.patch.lo i j (.inl a),lower,clipMargins,min_eq_left d,fan_order d]
  unfold level slope
  congr 1
  ring

theorem Match.initial (h : p.Match q) (i : UnitPt x) (j : UnitPt y) (d : min x y ≤ p.start) :
    p.law q x y = quadraticBound x y := by
  have z : ∀ ⦃v u⦄, UnitPt v → UnitPt u → v ≤ p.start → v ≤ u → p.law q v u = quadraticBound v u := by
    intro v u l r m n
    have t := m.trans h.lo.width.le
    rw [h.law_low l r t n,(before m).1,(before m).2,quadraticBound,
      (q_wing.patch q_other).lo l r (.inl t),clipMargins,min_eq_left n,fan_order n]
    simp
  rcases le_total x y with w|w
  · rw [min_eq_left w] at d
    exact z i j d w
  rw [min_eq_right w] at d
  rw [law_sym,global_sym]
  exact z j i d w

end Pulse
end CommonBounds
