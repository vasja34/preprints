module

public import CommonBounds.TwoPrices
public import CommonBounds.Block

/-! # The price of concavity at one designated cut -/
@[expose] public section
noncomputable section
namespace CommonBounds.Price

open Real
def rowLaw (B : Sheet) : Prop :=
  freeLaw B ∧ ∀ ⦃y⦄, UnitPt y → Bends 0 1 (fun x => B x y)
def bothLaw (B : Sheet) : Prop := Shaped B ∧ Covers (BelowDiag squareCeiling) B
def attainable (Q : Sheet → Prop) (t : ℝ) : Set ℝ := {v | ∃ B, Q B ∧ B t t = v}
def oneValue (s : ℝ) := s^3*(1+2*s)/(1+s+s^2)
def twoValue (s : ℝ) := (4*s^3-s^4)/3

variable {s t : ℝ}

theorem zero_charge (i : UnitPt t) : IsLeast (attainable freeLaw t) (t^2) := by
  have k : t^2 ≤ t := by nlinarith [i.1,i.2]
  constructor
  · refine ⟨cap t (t^2),⟨cap_law (sq_nonneg _) (by nlinarith [sq_nonneg (1-t)]),?_⟩,cap_at k⟩
    intro C c _ _ x y
    exact cap_above c.1 i (c.2 i) x y
  rintro _ ⟨B,b,rfl⟩
  exact cover_floor b i

theorem one_row (i : UnitPt t) :
    IsLeast (attainable rowLaw t) (rowSeed quadraticGap t t) := by
  have c := quadratic_tent.seed_covers
  rw [parabolic_quad] at c
  constructor
  · exact ⟨_,⟨⟨quadratic_tent.seed_copula,c⟩,fun _ a =>
        quadratic_tent.arc.knots.bend_x a⟩,rfl⟩
  rintro _ ⟨B,⟨⟨_,g⟩,r⟩,rfl⟩
  rw [← parabolic_quad] at g
  exact quadratic_tent.seed_forced g r i i

theorem row_value (i : 0 < s) (h : s ≤ 1/2) :
    rowSeed quadraticGap (s^2) (s^2) = oneValue s := by
  have j : s^2 ≤ 1/4 := by nlinarith
  have k : s^2 ≤ s := by nlinarith
  have m : (s^2)^2 ≤ s^2 := by nlinarith [sq_nonneg s]
  have n : s^2 ≠ 1 := by linarith
  have a : (s^2)^2 < s := m.trans_lt (by nlinarith)
  have p : 0 < 1+s+s^2 := by positivity
  unfold rowSeed contactInterpolant rowMix rowWeight oneValue
  rw [quadratic_contact_lower (sq_nonneg _) (by linarith),quadratic_contact_early (sq_nonneg _) j,
    Real.sqrt_sq i.le,min_eq_right m,min_eq_left k,ite_eq_right (pow_ne_zero 2 i.ne'),ite_eq_right n]
  have w : (s^2-(s^2)^2)/(s-(s^2)^2) = s*(1+s)/(1+s+s^2) :=
    (div_eq_div_iff (sub_pos.mpr a).ne' p.ne').mpr (by ring)
  rw [w]
  field_simp
  ring

theorem three_minima (i : 0 < s) (h : s ≤ 1/2) :
    IsLeast (attainable freeLaw (s^2)) (s^4) ∧
    IsLeast (attainable rowLaw (s^2)) (oneValue s) ∧
    IsLeast (attainable bothLaw (s^2)) (twoValue s) := by
  have k : UnitPt (s^2) := ⟨sq_nonneg _,by nlinarith⟩
  have v := one_row k
  rw [row_value i h] at v
  have d : quadraticBound (s^2) (s^2) = twoValue s := by
    rw [global_square k.1 (by nlinarith),rootLevel,Real.sqrt_sq i.le,twoValue]
    ring
  refine ⟨by rw [show s^4=(s^2)^2 by ring]; exact zero_charge k,v,
    ⟨quadraticBound,⟨global_least.1,global_least.2.1⟩,d⟩,?_⟩
  rintro _ ⟨B,⟨b,c⟩,rfl⟩
  rw [← d]
  exact global_least.2.2 b c k k

theorem charges (i : 0 < s) (h : s ≤ 1/2) :
    oneValue s-s^4 = s^3*(1-s)*(1+s)^2/(1+s+s^2) ∧
    twoValue s-oneValue s = s^3*(1-s)^3/(3*(1+s+s^2)) ∧
    s^4 < oneValue s ∧ oneValue s < twoValue s := by
  have p : 0 < 1+s+s^2 := by positivity
  have q : 0 < 1-s := by linarith
  have a : oneValue s-s^4 = s^3*(1-s)*(1+s)^2/(1+s+s^2) := by
    unfold oneValue
    field_simp
    ring
  have b : twoValue s-oneValue s = s^3*(1-s)^3/(3*(1+s+s^2)) := by
    unfold twoValue oneValue
    field_simp
    ring
  refine ⟨a,b,sub_pos.mp ?_,sub_pos.mp ?_⟩
  · rw [a]; positivity
  rw [b]; positivity

theorem three_example :
    IsLeast (attainable freeLaw (1/16)) (1/256) ∧
    IsLeast (attainable rowLaw (1/16)) (1/56) ∧
    IsLeast (attainable bothLaw (1/16)) (5/256) ∧
    ((1:ℝ)/56-1/256)/(5/256-1/256) = 25/28 ∧
    ((5:ℝ)/256-1/56)/(5/256-1/256) = 3/28 := by
  have k := three_minima (s := 1/4) (by norm_num) (by norm_num)
  norm_num [oneValue,twoValue] at k ⊢
  exact k

end CommonBounds.Price
