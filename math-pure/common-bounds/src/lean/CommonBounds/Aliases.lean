module

public import CommonBounds.Symmetric
public import CommonBounds.Independence

/-! # Exact classification of the cuts and independent alternatives at every other cut -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Pulse

def unchangedZone (c x y : ℝ) : Prop := min x y ≤ c ∨ min (1-x) (1-y) ≤ c ∨
  (x = 3/8 ∧ y = 5/8) ∨ (x = 5/8 ∧ y = 3/8)

def continuationAt (t : ℝ) := (equalEnds (3/8-t)).law (equalEnds (3/8-t))

variable {x y t c : ℝ}

theorem outside_zone (u : ¬ CentralTest x y) :
    ∃ c, 1/4 ≤ c ∧ c < 3/8 ∧ unchangedZone c x y := by
  by_cases l : min x y < 3/8
  · exact ⟨max (1/4) (min x y),le_max_left _ _,max_lt (by norm_num) l,.inl (le_max_right _ _)⟩
  by_cases r : min (1-x) (1-y) < 3/8
  · exact ⟨max (1/4) (min (1-x) (1-y)),le_max_left _ _,max_lt (by norm_num) r,.inr (.inl (le_max_right _ _))⟩
  obtain ⟨i,j⟩ := le_min_iff.mp (le_of_not_gt l)
  obtain ⟨m,n⟩ := le_min_iff.mp (le_of_not_gt r)
  refine ⟨1/4,le_rfl,by norm_num,.inr (.inr ?_)⟩
  by_contra! v
  exact u ⟨⟨i,by linarith⟩,⟨j,by linarith⟩,by tauto⟩

theorem cross_corner {B : Sheet} (h : SquareCover B) : B (3/8) (5/8) = quadraticBound (3/8) (5/8) := by
  have i : UnitPt (3/8) := by constructor <;> norm_num
  have j : UnitPt (5/8) := by constructor <;> norm_num
  apply le_antisymm _ (h.above i j)
  rw [global_centre le_rfl (by norm_num) (by norm_num) le_rfl]
  unfold tile
  linarith only [h.1.le_x i j]

theorem preserved (a : 1/4 ≤ c) (l : c ≤ t) (r : t < 3/8)
    (i : UnitPt x) (j : UnitPt y) (d : unchangedZone c x y) :
    continuationAt t x y = quadraticBound x y := by
  have h := equal_match (sub_pos.mpr r) (show 3/8-t ≤ 1/8 by linarith)
  have e : c ≤ (equalEnds (3/8-t)).start := by
    simp only [start,equalEnds,motion,sub_sub_cancel,l]
  unfold continuationAt
  rcases d with m|m|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.initial i j (m.trans e)
  · apply sub_eq_zero.mp
    change excess _ x y = 0
    rw [h.reverse i j]
    exact sub_eq_zero.mpr (h.initial i.reflect j.reflect (m.trans e))
  · exact cross_corner h.covers
  rw [law_sym,global_sym]
  exact cross_corner h.covers

theorem different_law (l : 1/4 ≤ t) (r : t < 3/8) (u : t < x) (v : x ≤ 3/8) :
    quadraticBound x x < continuationAt t x x := by
  have h := equal_match (sub_pos.mpr r) (show 3/8-t ≤ 1/8 by linarith)
  exact h.departure (by simp only [start,equalEnds,motion,sub_sub_cancel]; exact u) v

theorem independent_covers (i : UnitPt x) (j : UnitPt y) (e : ¬ CentralTest x y) :
    ∃ c, 1/4 ≤ c ∧ c < 3/8 ∧
      (∀ t : Ioo c (3/8 : ℝ), SquareCover (continuationAt t.val) ∧
        continuationAt t.val x y = quadraticBound x y ∧
        quadraticBound (3/8) (3/8) < continuationAt t.val (3/8) (3/8)) ∧
      AffineIndependent ℝ (fun t : Ioo c (3/8 : ℝ) =>
        fun s : Icc c (3/8 : ℝ) => continuationAt t.val s.val s.val) := by
  obtain ⟨c,a,b,d⟩ := outside_zone e
  refine ⟨c,a,b,?_,ordered_departures (fun t => quadraticBound t t) _ ?_ ?_⟩
  · intro t
    obtain ⟨l,r⟩ := t.property
    exact ⟨(equal_match (sub_pos.mpr r) (by linarith)).covers,
      preserved a l.le r i j d,different_law (a.trans l.le) r r le_rfl⟩
  · intro t s w
    have k : UnitPt s.val := ⟨le_trans (by norm_num) (a.trans s.property.1),
      s.property.2.trans (by norm_num)⟩
    exact preserved (a.trans s.property.1) w t.property.2 k k (.inl (min_le_left _ _))
  intro t s w
  exact different_law (a.trans t.property.1.le) t.property.2 w s.property.2

theorem identifies_iff (i : UnitPt x) (j : UnitPt y) : Identifies x y ↔ CentralTest x y := by
  refine ⟨?_,CentralTest.identifies⟩
  intro u
  by_contra e
  obtain ⟨c,_,b,d,_⟩ := independent_covers i j e
  obtain ⟨t,l,r⟩ := exists_between b
  obtain ⟨k,w,z⟩ := d ⟨t,l,r⟩
  have a : UnitPt (3/8) := by constructor <;> norm_num
  exact z.ne (u k w a a).symm

end CommonBounds
