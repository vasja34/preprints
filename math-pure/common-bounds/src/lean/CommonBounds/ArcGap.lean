module

public import CommonBounds.Peaks

/-! # A single base ceiling for every deterministic interrogation -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {t x y ε : ℝ}

def arcGap (t : ℝ) := min (t-t/(4-3*t)) (1-t)

theorem arc_positive (i : UnitPt t) : 0 < 4-3*t := by linarith [i.2]

theorem arc_tent : Tent arcGap where
  bend := by
    intro x y z a b c d
    have e : Chord (fun t => 1-t) x y z := by unfold Chord; linarith
    have u : Chord (fun t => t-t/(4-3*t)) x y z := by
      have i : 0 < 4-3*x := by linarith
      have j : 0 < 4-3*y := by linarith
      have k : 0 < 4-3*z := by linarith
      unfold Chord
      field_simp (disch := linarith)
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c))
        (sub_nonneg.mpr (b.trans c))]
    exact u.infimum e b c
  pos := by
    intro t i
    refine le_min (sub_nonneg.mpr ?_) (sub_nonneg.mpr i.2)
    rw [div_le_iff₀ (arc_positive i)]
    nlinarith [i.1,i.2]
  cap := by
    intro t i
    exact (min_le_left _ _).trans (sub_le_self _ (div_nonneg i.1 (arc_positive i).le))
  edge := fun _ _ => min_le_right _ _

theorem arc_top (i : UnitPt t) : arcGap t ≤ 1/3 := by
  apply le_trans (min_le_left _ _)
  rw [sub_le_comm,le_div_iff₀ (arc_positive i)]
  linarith [sq_nonneg (3*t-2)]

theorem arc_upper (i : UnitPt x) (j : UnitPt y) :
    commonBound arcGap x y ≤ testPlane (1/5) x y := by
  refine plane_upper arc_tent ?_ i j
  intro C f a b g h ab
  have w := f.1.le_x g h
  rcases le_total b (2/3) with l|l
  · have u : b-b/(4-3*b) ≤ 1-b := by
      rw [sub_le_comm,le_div_iff₀ (arc_positive h)]
      linarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr l)]
    have v := diagonal_step f g h ab le_rfl
    rw [arcGap,min_eq_left u,sub_sub_cancel,le_div_iff₀ (arc_positive h)] at v
    unfold testPlane
    linarith only [v,w,mul_nonneg (sub_nonneg.mpr w) h.1]
  rcases le_total (2/3) a with r|r
  · have u : 1-a ≤ a-a/(4-3*a) := by
      rw [le_sub_comm,div_le_iff₀ (arc_positive g)]
      linarith [mul_nonneg (sub_nonneg.mpr g.2) (sub_nonneg.mpr r)]
    have v := diagonal_step f g h le_rfl ab
    rw [arcGap,min_eq_right u] at v
    unfold testPlane
    linarith only [v,g.2,h.2,mul_nonneg (sub_nonneg.mpr g.2) (sub_nonneg.mpr h.2)]
  · have v := diagonal_step f g h r l
    norm_num [arcGap] at v
    apply plane_across (h := 1/3) (by norm_num) (by norm_num) g _ w v
    unfold testPlane
    linarith [sq_nonneg (a-1/3)]

theorem noise_pair (l : 0 ≤ ε) (r : ε ≤ 1/8) :
    ∃ q, Tent q ∧ (∀ ⦃t⦄, UnitPt t → Ambiguous arcGap q ε t) ∧ Separated arcGap q (4*ε/5) := by
  have a := arc_tent.clipped (show 0 ≤ 1/3-2*ε by linarith)
  refine ⟨_,a,?_,?_⟩
  · intro t i
    unfold Ambiguous inputDiagonal trimGap
    rw [abs_le]
    rcases le_total (arcGap t) (1/3-2*ε) with u|u
    · rw [min_eq_left u]
      constructor <;> linarith
    · rw [min_eq_right u]
      constructor <;> linarith [arc_top i]
  · have i : UnitPt (1/3) := by norm_num [UnitPt]
    have j : UnitPt (2/3-2*ε) := by constructor <;> linarith
    have h := a.saturated i j (by linarith) (by
      intro z _ _ _
      exact le_trans (min_le_right _ _) (by linarith))
    refine ⟨_,_,i,j,?_⟩
    rw [h]
    have u := arc_upper i j
    unfold testPlane at u
    linarith only [u]

end CommonBounds
