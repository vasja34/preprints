module

public import CommonBounds.Deficit

/-! # Two nearby least laws with a larger separation of ceilings -/

@[expose] public section
noncomputable section
namespace CommonBounds

def shelfGap (Q t : ℝ) := min (min t (1-t)) Q
def cutGap (Q d t : ℝ) := min (shelfGap Q t) ((t+Q)/2-d)

variable {Q d v u z : ℝ}

theorem shelf_tent (p : 0 < Q) : Tent (shelfGap Q) where
  bend := by
    intro x y z _ l r _
    have a : Chord (fun t => t) x y z := by unfold Chord; linarith
    have b : Chord (fun t => 1-t) x y z := by unfold Chord; linarith
    have c : Chord (fun _ => Q) x y z := by unfold Chord; linarith
    exact (a.infimum b l r).infimum c l r
  pos := fun _ i => le_min (le_min i.1 (sub_nonneg.mpr i.2)) p.le
  cap := fun _ _ => (min_le_left _ _).trans (min_le_left _ _)
  edge := fun _ _ => (min_le_left _ _).trans (min_le_right _ _)

theorem cut_tent (p : 0 < Q) (b : 2*d ≤ Q) : Tent (cutGap Q d) where
  bend := by
    intro x y z u' l r v'
    have c : Chord (fun t => (t+Q)/2-d) x y z := by unfold Chord; linarith
    exact ((shelf_tent p).bend u' l r v').infimum c l r
  pos := fun _ i => le_min ((shelf_tent p).pos i) (by linarith [i.1])
  cap := fun _ i => (min_le_left _ _).trans ((shelf_tent p).cap i)
  edge := fun _ i => (min_le_left _ _).trans ((shelf_tent p).edge i)

theorem cut_distance (p : 0 < Q) (j : 0 ≤ d) (i : UnitPt z) :
    inputDiagonal (shelfGap Q) z ≤ inputDiagonal (cutGap Q d) z ∧
    inputDiagonal (cutGap Q d) z ≤ inputDiagonal (shelfGap Q) z+d := by
  unfold inputDiagonal cutGap
  refine ⟨sub_le_sub_left (min_le_left _ _) _,?_⟩
  have zq : shelfGap Q z ≤ Q := min_le_right _ _
  have g : shelfGap Q z-d ≤ min (shelfGap Q z) ((z+Q)/2-d) :=
    le_min (by linarith) (by linarith [(shelf_tent p).cap i,zq])
  linarith

theorem cut_at_peak (p : Q ≤ 1/2) (j : 0 ≤ d) :
    inputDiagonal (cutGap Q d) Q - inputDiagonal (shelfGap Q) Q = d := by
  unfold inputDiagonal cutGap shelfGap
  rw [min_eq_left (by linarith : Q ≤ 1-Q),min_self,min_eq_right (by linarith)]
  ring

theorem cut_window (p : 0 < Q) (j : 0 ≤ d) (t : Q+2*d ≤ 1-Q)
    (i : UnitPt v) (k : UnitPt u) (l : v ≤ u)
    (e : ∀ ⦃s⦄, v ≤ s → s ≤ u → cutGap Q d s ≤ u-v)
    (m : commonBound (shelfGap Q) v u < v) :
    0 < v+Q-u ∧ v+(v+Q-u) ≤ 2*d := by
  have n : ¬ ∀ ⦃s⦄, v ≤ s → s ≤ u → shelfGap Q s ≤ u-v :=
    fun a => m.ne (((shelf_tent p).contact_iff i k l).mpr a)
  push Not at n
  obtain ⟨s,f,h,g⟩ := n
  have a := e f h
  have r : (s+Q)/2-d ≤ u-v :=
    (min_le_iff.mp a).resolve_left g.not_ge
  have y : s < Q+2*d := by linarith [show shelfGap Q s ≤ Q from min_le_right _ _]
  have w : u < Q+2*d := by
    by_contra! o
    have c : Q ≤ cutGap Q d (Q+2*d) := by
      unfold cutGap shelfGap
      simp only [le_min_iff]
      exact ⟨⟨⟨by linarith,by linarith⟩,le_rfl⟩,by linarith⟩
    linarith [e (f.trans y.le) o,show shelfGap Q s ≤ Q from min_le_right _ _]
  have x : Q-2*d < s := by linarith [(shelf_tent p).cap (show UnitPt s from
    ⟨i.1.trans f,h.trans k.2⟩)]
  have c : (u+Q)/2-d ≤ cutGap Q d u := by
    unfold cutGap shelfGap
    simp only [le_min_iff]
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,le_rfl⟩
  exact ⟨by linarith [show shelfGap Q s ≤ Q from min_le_right _ _],by linarith [e l le_rfl]⟩

theorem cut_chord (p : 0 < Q) (j : 0 ≤ d) (t : Q+2*d ≤ 1-Q)
    (i : UnitPt v) (k : UnitPt u) (l : v ≤ u)
    (e : ∀ ⦃s⦄, v ≤ s → s ≤ u → cutGap Q d s ≤ u-v) :
    v ≤ commonBound (shelfGap Q) v u+d^2/Q := by
  have h := shelf_tent p
  have c := (convex_ceiling h).1
  rcases le_or_gt v (commonBound (shelfGap Q) v u) with a|a
  · exact a.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨n,b⟩ := cut_window p j t i k l e a
  have s : UnitPt (v+Q) := ⟨add_nonneg i.1 p.le,by linarith⟩
  have w : commonBound (shelfGap Q) v (v+Q) = v := by
    apply h.saturated i s (by linarith)
    intro z _ _ _
    have d' : shelfGap Q z ≤ Q := min_le_right _ _
    linarith
  have y := c.bend.2 i.1 i.2 (le_refl 0) k.1 (by linarith : u ≤ v+Q) s.2
  unfold Chord at y
  rw [c.zeroRight i,w] at y
  have r : v*(v+Q-u) ≤ d^2 := by
    linarith only [sq_nonneg (v-(v+Q-u)),
      mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 2*d+(v+(v+Q-u)) by linarith [i.1])]
  rw [← sub_le_iff_le_add',le_div_iff₀ p]
  linarith only [r,y,mul_nonneg i.1 (sub_nonneg.mpr a.le)]

theorem cut_pair (p : 0 < Q) (j : 0 ≤ d) (b : 2*d ≤ Q) (t : Q+2*d ≤ 1-Q) :
    Under (commonBound (shelfGap Q)) (commonBound (cutGap Q d)) ∧
    Under (commonBound (cutGap Q d)) (addOffset (commonBound (shelfGap Q)) (d^2/Q)) := by
  have a := shelf_tent p
  have c := cut_tent p b
  refine ⟨(ceiling_order a c).mpr (fun _ i => (cut_distance p j i).1),?_⟩
  apply (convex_shortfall c (convex_ceiling a).1 (show 0 ≤ d^2/Q by positivity)).mp
  intro x x0 x1
  have i : UnitPt x := ⟨x0,x1⟩
  have k := c.upper_unit i
  have l := c.arc.above i
  obtain ⟨F,f,g⟩ := c.upper_hit i
  have w := cut_chord p j t i k l (fun _ s r => by linarith [diagonal_step f i k s r])
  exact ⟨w,by rw [a.symmetry i k] at w; exact w⟩

end CommonBounds
