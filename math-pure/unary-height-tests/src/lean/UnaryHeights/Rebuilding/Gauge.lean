module

public import UnaryHeights.Rebuilding.Cut

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {X Y Z : b.SubU i} {S R : b.T.Sub i}

def cost (X Y : b.SubU i) : ℝ≥0∞ :=
  ⨆ D : b.T.C i, b.T.rel (b.part D.val X) (b.part D.val Y)

theorem lower {D : b.T.Sub i} (d : D ∈ b.T.C i) (X Y : b.SubU i) :
    b.T.rel (b.part D X) (b.part D Y) ≤ b.cost X Y :=
  le_iSup (fun E : b.T.C i => b.T.rel (b.part E.val X) (b.part E.val Y)) ⟨D,d⟩

theorem vanish (x : b.Push X) (y : b.Push Y) (h : X ≤ Y) : b.cost X Y = 0 := by
  apply nonpos_iff_eq_zero.mp
  exact iSup_le fun D => (b.T.rel_eq_zero_of_le (b.part_mono D.2 x y h)).le

theorem strict (x : b.Push X) (y : b.Push Y) (h : b.cost X Y = 0) : X ≤ Y := by
  intro v hv
  obtain ⟨D,d,m⟩ := b.covers v
  have e := b.T.strict (nonpos_iff_eq_zero.mp ((b.lower d X Y).trans_eq h))
  rw [← b.le (b.part_small _ _),b.eq d x,b.eq d y] at e
  exact (e (show v ∈ b.sect D ⊓ X from ⟨m,hv⟩)).2

theorem restrict (x : b.Push X) (y : b.Push Y) : b.cost X (X ⊓ Y) = b.cost X Y := by
  unfold cost
  apply iSup_congr
  intro D
  rw [b.part_inf D.2 x y,b.T.rel_inf]

theorem chain (x : b.Push X) (y : b.Push Y) (z : b.Push Z) (e : Z ≤ Y) (f : Y ≤ X) :
    b.cost X Z = b.cost X Y + b.cost Y Z := by
  unfold cost
  rw [ENNReal.iSup_add_iSup]
  · apply iSup_congr
    intro D
    exact b.T.rel_add (b.part_mono D.2 z y e) (b.part_mono D.2 y x f)
  · intro D E
    have w := (b.T.C i).sup_mem D.2 E.2
    exact ⟨⟨_,w⟩,add_le_add (b.increasing w D.2 le_sup_left x y)
      (b.increasing w E.2 le_sup_right y z)⟩

theorem probe (x : b.Push X) (_y : b.Push Y) (s : S ∈ b.T.C i) (h : b.sect S ≤ X) :
    b.T.rel S (b.part S Y) ≤ b.cost X Y := by
  simpa only [b.hit s x h] using b.lower s X Y

theorem bound (x : b.Push X) (y : b.Push Y) {c : ℝ≥0∞}
    (h : ∀ S ∈ b.T.C i, b.sect S ≤ X → b.T.rel S (b.part S Y) ≤ c) : b.cost X Y ≤ c := by
  apply iSup_le
  intro D
  have s := b.part_small D.val X
  have l : b.sect (b.part D.val X) ≤ X := (b.eq D.2 x).trans_le inf_le_right
  have r := h _ s l
  rwa [b.subpart D.2 s (b.part_le D.2 x) y,inf_comm,b.T.rel_inf] at r

theorem bounded_target (s : S ∈ b.T.C i) (r : R ∈ b.T.C i) :
    b.T.rel S (b.part S (b.sect R)) = b.T.rel S R := by
  rw [part,← b.meet,b.uncut ((b.T.C i).inf_mem s r),b.T.rel_inf]

theorem old_cost (s : S ∈ b.T.C i) (r : R ∈ b.T.C i) :
    b.cost (b.sect S) (b.sect R) = b.T.rel S R := by
  have x := b.pure (X:=b.sect S) ⟨_,s,rfl⟩
  have y := b.pure (X:=b.sect R) ⟨_,r,rfl⟩
  refine le_antisymm (b.bound x y ?_) ((b.bounded_target s r).symm.trans_le (b.probe x y s le_rfl))
  intro D d l
  rw [b.bounded_target d r]
  exact b.T.toMeasuredSubmoduleSystem.rel_bound_enn_real ((b.le d).mp l) R

end Base

end CoveredGeometry
