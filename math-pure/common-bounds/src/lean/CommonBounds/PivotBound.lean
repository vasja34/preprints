module

public import CommonBounds.NewContacts

/-! # A lower bound forced by two contacts one scale apart -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {q f : ℝ → ℝ} {a s h t B : ℝ}

theorem Slope.paired (g : Slope q a) (p : 0 < h) (i : 0 ≤ t) (u : t+h ≤ 1) :
    (t+h-a*t)*(t-commonBound (trimGap q h) t t) ≤ h*(t-a*t) := by
  have j : UnitPt t := ⟨i,by linarith⟩
  have e := le_add_of_nonneg_right p.le (a:=t)
  have z : UnitPt (t+h) := ⟨i.trans e,u⟩
  have v := g.trim p
  obtain ⟨C,c,w⟩ := v.tent.attain j z e fun x _ _ _ =>
    (min_le_right _ _).trans (show h ≤ t+h-t by linarith)
  have b := convex_ceiling v.tent
  have y := b.2.1 c j z
  rw [w] at y
  have k := (v.at_contact b.2.1 j).1
  have l := mul_le_of_le_one_left i g.lt.le
  have m := b.1.bend.2 i j.2 (mul_nonneg g.pos i) l e u
  unfold Chord at m
  linarith only [m,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left k p.le]

theorem InteriorRoot.pivot_lower (g : InteriorRoot s) (v : Slope q (s^2))
    (p : 0 < h) (u : pivot s*h+h ≤ 1) :
    pivot s*h-joinSlope s*h ≤ commonBound (trimGap q h) (pivot s*h) (pivot s*h) := by
  have b := v.paired p (mul_pos g.apex p).le u
  have x : pivot s*h-s^2*(pivot s*h) = s*h := by
    linear_combination h*g.left
  rw [show pivot s*h+h-s^2*(pivot s*h)=(1+s)*h by linarith,x] at b
  have y := g.pos
  have k : (1+s)*joinSlope s = s := mul_div_cancel₀ _ (by positivity : (1:ℝ)+s ≠ 0)
  apply le_of_mul_le_mul_left _ (show 0 < (1+s)*h by positivity)
  linarith only [b,congrArg (fun z => z*h^2) k]

theorem InteriorRoot.pivot_normal (g : InteriorRoot s) (v : Slope q (s^2))
    (p : 0 < h) (u : pivot s*h+h ≤ 1) :
    amplitude s ≤ h^(criticalExponent (s^2)-1)*normalRatio (trimGap q h) (s^2) (pivot s*h) := by
  have e := g.apex
  have y := g.pivot_lower v p u
  unfold normalRatio diagonalExcess amplitude
  rw [Real.mul_rpow e.le p.le,Real.rpow_sub_one p.ne']
  have i := Real.rpow_pos_of_pos p (criticalExponent (s^2))
  have j := Real.rpow_pos_of_pos e (criticalExponent (s^2))
  field_simp
  linarith only [y]

theorem InteriorRoot.global_floor (g : InteriorRoot s) (v : Slope q (s^2))
    (e : CoefficientCurve q (s^2) f) (i : h ∈ Ioc (0:ℝ) 1) :
    amplitude s ≤ h^(criticalExponent (s^2)-1)*f h := by
  have z := g.apex
  let t := min h (1/(pivot s+1))
  have p : 0 < t := lt_min i.1 (by positivity)
  have l : t ≤ h := min_le_left _ _
  have k : t ∈ Ioc (0:ℝ) 1 := ⟨p,l.trans i.2⟩
  have u : pivot s*t+t ≤ 1 := by
    have o := (le_div_iff₀ (show 0 < pivot s+1 by positivity)).mp
      (show t ≤ 1/(pivot s+1) from min_le_right _ _)
    linarith
  have d := (v.trim p).normal_bound (e k) (mul_pos z p) (by linarith)
  exact (g.pivot_normal v p u).trans ((mul_le_mul_of_nonneg_left d
    (Real.rpow_nonneg p.le _)).trans (trim_order v p l (e i) (e k)).2)

end CommonBounds
