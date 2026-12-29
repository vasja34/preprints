module

public import CommonBounds.Least

/-! # Contacts below the independence diagonal -/

@[expose] public section
noncomputable section
namespace CommonBounds

def squareCeiling (t : ℝ) := t^2
def quadraticContact (t : ℝ) := if t ≤ 1/4 then √t else t+1/4

variable {x y t z : ℝ}

theorem pad_quad : reflectedCeiling squareCeiling = squareCeiling := by
  funext s
  unfold reflectedCeiling squareCeiling
  ring

theorem reach_start (t0 : 0 < t) (ta : t ≤ 3/8) : t < quadraticContact t := by
  unfold quadraticContact
  split
  · exact (Real.lt_sqrt t0.le).mpr (by nlinarith)
  · linarith

theorem reach_up (t0 : 0 ≤ t) (ta : t ≤ 3/8) : t ≤ quadraticContact t := by
  rcases t0.eq_or_lt with e|h
  · subst t
    simp [quadraticContact]
  exact (reach_start h ta).le

theorem reach_top (ta : t ≤ 3/8) : quadraticContact t ≤ 5/8 := by
  unfold quadraticContact
  split
  · exact (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 5/8)).mpr (by linarith)
  · linarith

theorem reach_witness (t0 : 0 ≤ t) (ta : t ≤ 3/8) :
    BelowDiag squareCeiling (draw (rampTrackValue t (quadraticContact t - t))) := by
  apply (ramp_track t0 (sub_nonneg.mpr (reach_up t0 ta))).obeys
  · intro z hz
    unfold rampTrackValue squareCeiling quadraticContact
    split
    · rename_i ht
      rcases le_total (√t) z with e|e
      · apply (min_le_left _ _).trans
        exact (Real.sqrt_le_left hz.1).mp e
      apply (min_le_right _ _).trans
      refine max_le (sq_nonneg z) ?_
      have u := (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/2)).mpr (by linarith : t ≤ (1/2)^2)
      linarith only [Real.sq_sqrt t0,mul_nonneg (sub_nonneg.mpr e)
        (show 0 ≤ 1-√t-z by linarith)]
    · apply (min_le_right _ _).trans
      exact max_le (sq_nonneg z) (by linarith only [sq_nonneg (z-1/2)])
  · intro z _
    unfold squareCeiling
    linarith only [sq_nonneg (1-z)]

theorem quad_gate : Gate squareCeiling quadraticContact (3/8) (5/8) (1/2) where
  left := by norm_num
  lo := by norm_num
  hi := by norm_num
  right := by norm_num
  order := fun _ l r => reach_up l r
  top := fun _ _ r => reach_top r
  hit := by
    intro t h i
    have e := reach_up h i
    refine ⟨_,(reach_witness h i).flip,?_⟩
    exact ramp_hit ⟨h,by linarith⟩ ⟨h.trans e,by linarith [reach_top i]⟩ e
  shadow := by
    intro y h i
    rcases le_or_gt y (1/2) with q|q
    · have k : y^2 ≤ 1/4 := by nlinarith
      refine ⟨y^2,sq_nonneg _,by linarith,?_,?_⟩
      · rw [quadraticContact,ite_eq_left k,Real.sqrt_sq h]
      intro F f x x0 xy _
      have u : UnitPt y := ⟨h,by linarith⟩
      exact (f.1.mono_x x0 xy u.2 u).trans (f.2 u)
    refine ⟨y-1/4,by linarith,by linarith,?_,?_⟩
    · rw [quadraticContact,ite_eq_right (by linarith : ¬ y-1/4 ≤ 1/4)]
      ring
    intro F f x x0 _ xm
    have u : UnitPt (1/2) := by constructor <;> norm_num
    have v : UnitPt y := ⟨h,by linarith⟩
    have e := f.2 u
    unfold squareCeiling at e
    linarith only [e,f.1.mono_x x0 xm u.2 v,f.1.lip_y u u.1 q.le v.2]

theorem quad_reverse : Gate (reflectedCeiling squareCeiling) quadraticContact (1-5/8) (1-3/8) (1-1/2) := by
  rw [pad_quad]
  convert quad_gate using 1 <;> norm_num

/-- The bound on the whole square is equivalent to four one-parameter
checks, two orientations on each of two reflected halves. -/
theorem quad_test {D : Sheet} (d : Copula D) (ε : ℝ) :
    Within squareCeiling D ε ↔ Tests D quadraticContact (3/8) ε ∧ Tests (survivalTransform D) quadraticContact (3/8) ε := by
  rw [quad_gate.iff_tests quad_reverse d,show (1:ℝ)-5/8 = 3/8 by norm_num]

end CommonBounds
