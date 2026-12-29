module

public import CommonBounds.Corners
public import CommonBounds.Samples

/-! # The extra contacts created by truncating the diagonal deficit -/

@[expose] public section
noncomputable section
namespace CommonBounds

variable {q : ℝ → ℝ} {a s x y h w : ℝ}

theorem Slope.trimmed_top (f : Slope q a) (p : 0 < h) (i : UnitPt x)
    (j : UnitPt y) (l : x ≤ y) :
    inputTop (trimGap q h) x y = max (inputTop q x y) (min x (y-h)) := by
  have m := (f.trim p).tent
  have u := (m.interval_top i j l).mp (le_refl _)
  have b := (f.tent.interval_top i j l).mp (le_refl _)
  apply le_antisymm
  · rcases le_or_gt (inputTop (trimGap q h) x y) (y-h) with r|r
    · exact le_max_of_le_right (le_min u.1 r)
    apply le_max_of_le_left
    apply (f.tent.interval_top i j l).mpr
    refine ⟨u.1,?_⟩
    intro t d e
    have z := u.2 d e
    unfold trimGap at z
    rcases le_total (q t) h with o|o
    · rwa [min_eq_left o] at z
    rw [min_eq_right o] at z
    exact False.elim (r.not_ge z)
  apply max_le
  · exact (m.interval_top i j l).mpr ⟨b.1,fun _ d e =>
      (b.2 d e).trans (sub_le_sub_left (min_le_left _ _) _)⟩
  exact (m.interval_top i j l).mpr ⟨min_le_left _ _,fun _ _ _ =>
    (min_le_right _ _).trans (sub_le_sub_left (min_le_right _ _) _)⟩

def allowance (a h : ℝ) := max 0 (1-(h/(1-a))^(criticalExponent a-1))

theorem Slope.allowance_unit (f : Slope q a) (p : 0 < h) : UnitPt (allowance a h) := by
  have pos := div_pos p (sub_pos.mpr f.lt)
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (Real.rpow_nonneg pos.le _))⟩

theorem Slope.affine_bounds (f : Slope q a) (d : a*y ≤ x) :
    a*y ≤ gammaSlope a*(x+y) ∧ gammaSlope a*(x+y) ≤ x := by
  have e := congrArg (fun b => b*y) f.gamma
  constructor
  · linarith only [e,mul_le_mul_of_nonneg_left d f.base.1]
  linarith only [e,mul_le_mul_of_nonneg_left d (show 0 ≤ 1-gammaSlope a by linarith [f.base.2])]

theorem InteriorRoot.joined_offset (g : InteriorRoot s) (f : Slope q (s^2))
    (p : 0 < h) (i : UnitPt x) (j : UnitPt y) (l : x ≤ y) :
    min x (y-h) ≤ joinedCap q s h (allowance (s^2) h) x y := by
  have v := f.allowance_unit p
  unfold joinedCap clipMargins
  rw [min_eq_left l]
  split
  · rename_i e
    apply le_min (min_le_left _ _)
    have d := f.affine_bounds e.1
    have u := g.scaled_inside p i.1 l e.1
    have b := f.surplus j l e.1
    have w := sub_nonneg.mpr d.2
    unfold perturbation
    rcases le_total (y-h) (s^2*y) with c|c
    · have r := Real.rpow_nonneg j.1 (criticalExponent (s^2)-1)
      refine (min_le_right _ _).trans (c.trans (d.1.trans ?_))
      exact le_add_of_le_of_nonneg (sub_nonneg.mp ((mul_nonneg r w).trans b))
        (mul_nonneg v.1 (sub_nonneg.mpr u))
    have r : h/(1-s^2) ≤ y := (div_le_iff₀ (sub_pos.mpr g.lt)).mpr (by linarith)
    have o : 1-allowance (s^2) h ≤ y^(criticalExponent (s^2)-1) := by
      have t := Real.rpow_le_rpow (div_pos p (sub_pos.mpr g.lt)).le r
        (show 0 ≤ criticalExponent (s^2)-1 by linarith [g.exp])
      exact le_trans (sub_le_comm.mp (le_max_right _ _)) t
    have h1 := (mul_le_mul_of_nonneg_right o w).trans b
    have h2 := mul_le_mul_of_nonneg_left (g.scaled_offset p i.1 l) v.1
    have h3 := mul_le_mul_of_nonneg_left (min_le_left x (y-h)) (sub_nonneg.mpr v.2)
    linarith only [h1,h2,h3]
  exact min_le_left _ _

theorem Tent.under_symmetric {B : Sheet} (f : Tent q)
    (b : Separate 0 1 B) (sym : ∀ ⦃x y⦄, UnitPt x → UnitPt y → B x y = B y x)
    (k : ∀ ⦃x y⦄, UnitPt x → UnitPt y → x ≤ y → inputTop q x y ≤ B x y) :
    Under (commonBound q) B := by
  apply f.least_separate.2.2 b
  intro C c x y i j
  rcases le_total x y with l|l
  · exact (f.obstacle c i j l).trans (k i j l)
  rw [sym i j]
  exact (f.obstacle c.flip j i l).trans (k j i l)

theorem InteriorRoot.under_joined (g : InteriorRoot s) (f : Slope q (s^2)) (p : 0 < h) :
    Under (commonBound (trimGap q h)) (joinedCap q s h (allowance (s^2) h)) := by
  have v := (f.allowance_unit p).1
  refine (f.trim p).tent.under_symmetric (g.joined_shape f p v)
    (fun _ _ i j => f.tent.joined_sym i j) ?_
  intro x y i j l
  rw [f.trimmed_top p i j l]
  obtain ⟨C,c,k⟩ := f.tent.exact_top i j l
  rw [← k]
  exact max_le (((convex_ceiling f.tent).2.1 c i j).trans (g.joined_least f p v i j))
    (g.joined_offset f p i j l)

theorem InteriorRoot.linear_under {ρ τ : ℝ} (g : InteriorRoot s) (f : Slope q (s^2))
    (p : 0 < h) (m : 1 ≤ τ) (e : joinSlope s ≤ joinRate s*τ*(τ-1))
    (r : (pivot s+τ)*h ≤ ρ) (d : ∀ ⦃t⦄, UnitPt t → t ≤ ρ → inputDiagonal q t = s^2*t) :
    Under (commonBound (trimGap q h)) (scaledLaw s h) := by
  refine (f.trim p).tent.under_symmetric (g.scaled_bends p)
    (fun _ _ _ _ => scaled_sym ..) ?_
  intro x y i j l
  rcases le_total ρ y with u|u
  · exact (min_le_left _ _).trans (g.scaled_late m e p i.1 l (r.trans u))
  rw [f.trimmed_top p i j l]
  apply max_le _ (g.scaled_offset p i.1 l)
  have k := (f.tent.interval_top i j l).mp (le_refl _)
  rcases le_total x (s^2*y) with a|a
  · exact k.1.trans (g.scaled_wedge p i.1 l a)
  have z : inputTop q x y ≤ inputDiagonal q y := k.2 l le_rfl
  rw [d j u] at z
  exact z.trans ((f.affine_bounds a).1.trans (g.scaled_inside p i.1 l a))

end CommonBounds
