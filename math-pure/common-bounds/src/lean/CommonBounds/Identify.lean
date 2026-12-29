module

public import CommonBounds.Central

/-! # Propagation from one sharp evaluation inside the central square -/

@[expose] public section
noncomputable section
namespace CommonBounds

def Identifies (x y : ℝ) := ∀ ⦃B⦄, SquareCover B →
  B x y = quadraticBound x y → Agrees B quadraticBound

def InCore (x : ℝ) := 3/8 ≤ x ∧ x ≤ 5/8

def CentralTest (x y : ℝ) := InCore x ∧ InCore y ∧
  ¬ (x = 3/8 ∧ y = 5/8) ∧ ¬ (x = 5/8 ∧ y = 3/8)

def excess (B : Sheet) : Sheet := fun x y => B x y - quadraticBound x y

variable {x y t : ℝ} {B : Sheet}

theorem InCore.unit (i : InCore x) : UnitPt x :=
  ⟨le_trans (by norm_num) i.1,i.2.trans (by norm_num)⟩

theorem InCore.reflect (i : InCore x) : InCore (1-x) := by
  unfold InCore at *
  constructor <;> linarith

theorem SquareCover.flip (h : SquareCover B) : SquareCover (transposeSheet B) :=
  ⟨h.1.flip,fun _ f _ _ i j => h.2 (BelowDiag.flip f) j i⟩

theorem excess_flip (x y : ℝ) : excess (transposeSheet B) x y = excess B y x := by
  unfold excess transposeSheet
  rw [global_sym x y]

theorem excess_reflect (i : UnitPt x) (j : UnitPt y) :
    excess (survivalTransform B) (1-x) (1-y) = excess B x y := by
  unfold excess
  rw [global_reflected i.reflect j.reflect]
  unfold survivalTransform
  rw [sub_sub_cancel,sub_sub_cancel]
  ring

theorem SquareCover.core_rows (h : SquareCover B) (i : InCore x) :
    Bends (3/8) (5/8) (excess B x) := by
  intro u v w l d g r
  have q := h.1.bend.2 i.unit.1 i.unit.2 (le_trans (by norm_num) l) d g (r.trans (by norm_num))
  unfold Chord excess
  rw [global_centre i.1 i.2 l (d.trans (g.trans r)),global_centre i.1 i.2 (l.trans (d.trans g)) r,
    global_centre i.1 i.2 (l.trans d) (g.trans r)]
  unfold Chord at q
  unfold tile
  linarith only [q]

theorem SquareCover.excess_nonneg (h : SquareCover B) (i : UnitPt x) (j : UnitPt y) :
    0 ≤ excess B x y := sub_nonneg.mpr (h.above i j)

theorem SquareCover.left_zero (h : SquareCover B) (i : InCore x) (j : InCore y)
    (b : y < 5/8) (e : excess B x y = 0) : excess B x (3/8) = 0 := by
  have q := h.core_rows i le_rfl j.1 b.le le_rfl
  unfold Chord at q
  rw [e,mul_zero] at q
  have u := mul_nonneg (sub_nonneg.mpr j.1) (h.excess_nonneg i.unit (y := 5/8) (by constructor <;> norm_num))
  have t := h.excess_nonneg i.unit (y := 3/8) (by constructor <;> norm_num)
  by_contra c
  linarith only [q,u,mul_pos (sub_pos.mpr b) (lt_of_le_of_ne t (Ne.symm c))]

theorem SquareCover.lower_zero (h : SquareCover B) (i : InCore x) (j : InCore y)
    (d : x < 5/8) (b : y < 5/8) (e : B x y = quadraticBound x y) : Agrees B quadraticBound := by
  have k := h.left_zero i j b (sub_eq_zero.mpr e)
  rw [← excess_flip] at k
  have p := h.flip.left_zero (by constructor <;> norm_num) i d k
  rw [excess_flip] at p
  exact h.lower_pin (sub_eq_zero.mp p)

theorem CentralTest.identifies (s : CentralTest x y) : Identifies x y := by
  obtain ⟨i,j,m,n⟩ := s
  intro B h e
  by_cases q : x < 5/8 ∧ y < 5/8
  · exact h.lower_zero i j q.1 q.2 e
  have r : 3/8 < x ∧ 3/8 < y := by
    unfold InCore at i j
    constructor
    · by_contra! k
      exact m ⟨by linarith,by by_contra c; exact q ⟨by linarith,by grind⟩⟩
    · by_contra! k
      exact n ⟨by by_contra c; exact q ⟨by grind,by linarith⟩,by linarith⟩
  have u := h.reflect.lower_zero i.reflect j.reflect (by linarith) (by linarith)
    ((reflect_equality i.unit j.unit).mpr e)
  exact fun _ _ k l => (reflect_equality k l).mp (u k.reflect l.reflect)

theorem centre_characterization (h : SquareCover B) :
    B (1/2) (1/2) = 3/8 + 1/(96*Real.exp 1) ↔ Agrees B quadraticBound := by
  have s : CentralTest (1/2) (1/2) := by norm_num [CentralTest, InCore]
  rw [← centre_value]
  exact ⟨s.identifies h,fun e => e s.1.unit s.2.1.unit⟩

end CommonBounds
