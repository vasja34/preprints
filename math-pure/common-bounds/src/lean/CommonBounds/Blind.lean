module

public import CommonBounds.Distant

/-! # Missing intervals, contact and comparison for sampling lower bounds -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {m : ℕ} {a b c d x y w h : ℝ} {q : ℝ → ℝ}

/-- Queries may repeat, or coincide with either endpoint. -/
theorem empty_interval (s : Fin m → ℝ) (u : 0 < d) (l : a+(m+1:ℝ)*d ≤ b) :
    ∃ L R, a ≤ L ∧ R ≤ b ∧ R-L = d ∧ ∀ i, s i ≤ L ∨ R ≤ s i := by
  let p (j : Fin (m+1)) := a+j.val*d
  by_contra! fail
  have bad : ∀ j, ∃ i, p j < s i ∧ s i < p j+d := by
    intro j
    apply fail (p j) (p j+d)
    · exact le_add_of_nonneg_right (by positivity)
    · have v : (j.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      unfold p
      nlinarith
    · ring
  choose f hf using bad
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have sep : ∀ k t, k < t → p k+d ≤ p t := by
    intro k t o
    have v : (k.val : ℝ)+1 ≤ t.val := by exact_mod_cast (show k.val+1 ≤ t.val from o)
    unfold p
    nlinarith
  have t := hf i
  rw [e] at t
  rcases lt_or_gt_of_ne ne with v|v
  · exact (sep _ _ v).not_gt ((hf j).1.trans t.2)
  · exact (sep _ _ v).not_gt (t.1.trans (hf j).2)

theorem Tent.clipped (s : Tent q) (u : 0 ≤ h) : Tent (trimGap q h) where
  bend := by
    intro x y z l i j r
    have k : Chord (fun _ => h) x y z := by unfold Chord; linarith
    exact (s.bend l i j r).infimum k i j
  pos := fun _ i => le_min (s.pos i) u
  cap := fun _ i => (min_le_left _ _).trans (s.cap i)
  edge := fun _ i => (min_le_left _ _).trans (s.edge i)

theorem Tent.saturated (t : Tent q) (i : UnitPt x) (j : UnitPt y) (l : x ≤ y)
    (z : ∀ ⦃v⦄, UnitPt v → x ≤ v → v ≤ y → q v ≤ y-x) : commonBound q x y = x := by
  obtain ⟨_,f,e⟩ := t.attain i j l z
  exact le_antisymm ((convex_ceiling t).1.le_x i j) (e.ge.trans (t.least_separate.2.1 f i j))

def testPlane (w : ℝ) : Sheet := fun x y => w*(x+y)+(1-2*w)*x*y

theorem plane_upper (t : Tent q)
    (k : ∀ ⦃C⦄, BelowDiag (inputDiagonal q) C →
      ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ y → C x y ≤ testPlane w x y)
    (i : UnitPt x) (j : UnitPt y) : commonBound q x y ≤ testPlane w x y := by
  have g : Separate 0 1 (testPlane w) := by
    constructor <;> intro u _ _ v a b _ _ _ _ <;> unfold Chord testPlane <;> exact le_of_eq (by ring)
  refine t.least_separate.2.2 g ?_ i j
  intro C f v a l r
  rcases le_total v a with e|e
  · exact k f l r e
  · rw [show testPlane w v a = testPlane w a v by unfold testPlane; ring]
    exact k f.flip r l e

theorem plane_across (w0 : 0 ≤ w) (w1 : w ≤ 1/2) (i : UnitPt x)
    (u : x ≤ testPlane w x (x+h)) (b₁ : c ≤ x) (b₂ : c ≤ y-h) :
    c ≤ testPlane w x y := by
  have v : UnitPt (w+(1-2*w)*x) := by
    constructor <;> nlinarith [i.1,i.2]
  unfold testPlane at u ⊢
  rcases le_total (x+h) y with z|z
  · linarith only [b₁,u,mul_nonneg (sub_nonneg.mpr z) v.1]
  · linarith only [b₂,u,mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr v.2)]

end CommonBounds
