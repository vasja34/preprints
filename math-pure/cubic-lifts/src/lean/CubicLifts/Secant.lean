module

public import CubicLifts.Arc

/-! Squaring a unit secant removes its sign. Its direction then
depends only on the sum of the endpoints' arguments. -/

@[expose] public section
namespace CubicLifts.Spacing
open Real ComplexConjugate
noncomputable section

def ray (x y : ℂ) := (x-y)/(‖x-y‖ : ℂ)

theorem unit_ray {x y : ℂ} (h : x ≠ y) : ‖ray x y‖ = 1 := by
  rw [ray,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

theorem restore {x y : ℂ} (h : x ≠ y) : ‖x-y‖ • ray x y = x-y := by
  rw [Complex.real_smul,ray,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))]

theorem ray_square {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    ray x y ^ 2 = -x*y := by
  have hx' := product_norm x
  have hy' := product_norm y
  rw [hx,Complex.ofReal_one,one_pow] at hx'
  rw [hy,Complex.ofReal_one,one_pow] at hy'
  rw [ray,div_pow,div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))),← product_norm,map_sub]
  linear_combination y*(x-y)*hx' - x*(x-y)*hy'

theorem balance {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u+v‖^2 + ‖u-v‖^2 = 4 := by
  rw [parallelogram_law_with_norm ℝ,hu,hv]
  norm_num

theorem angle_ge {A B l : ℝ} (hA : 0 ≤ A) (hl : 0 ≤ l) (hu : l ≤ 1)
    (hs : A^2+B^2 = 4) (hp : l^2*(4-l^2) ≤ (A*B)^2) : l ≤ A := by
  by_contra! h
  have a : 0 < l^2-A^2 := by nlinarith
  have b : 0 < 4-l^2-A^2 := by nlinarith
  have hh : l^2*(4-l^2) ≤ A^2*(4-A^2) := by
    rw [show 4-A^2 = B^2 by linarith,← mul_pow]
    exact hp
  nlinarith [mul_pos a b]

theorem angle_eq {A B l : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 ≤ l)
    (hs : A^2+B^2 = 4) (hp : (A*B)^2 = l^2*(4-l^2)) : A = l ∨ B = l := by
  have h : (A^2-l^2)*(B^2-l^2) = 0 := by linear_combination hp - l^2*hs
  exact (mul_eq_zero.mp h).imp (fun e => (sq_eq_sq₀ hA hl).mp (sub_eq_zero.mp e))
    (fun e => (sq_eq_sq₀ hB hl).mp (sub_eq_zero.mp e))

theorem weighted {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a b m l : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (ha : m ≤ a) (hb : m ≤ b)
    (h : l ≤ ‖u+v‖) : m*l ≤ ‖a • u + b • v‖ := by
  have e : ‖a • u + b • v‖^2 = (a-b)^2 + a*b*‖u+v‖^2 := by
    rw [norm_add_sq_real,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,hu,hv,Real.norm_of_nonneg (hm.trans ha),Real.norm_of_nonneg (hm.trans hb)]
    ring
  apply (sq_le_sq₀ (mul_nonneg hm hl) (norm_nonneg _)).mp
  rw [e,mul_pow,sq m]
  have ha₀ := hm.trans ha
  have hb₀ := hm.trans hb
  exact le_add_of_nonneg_of_le (sq_nonneg _) (by gcongr)

variable {q : ℕ} [NeZero q]

def point (s : ℂ) (a : ZMod q) := s*ZMod.stdAddChar a

theorem point_norm {s : ℂ} (hs : s^2 = 1) (a : ZMod q) : ‖point s a‖ = 1 := by
  have h : ‖s‖^2 = 1^2 := by rw [← norm_pow,hs,norm_one,one_pow]
  rw [point,norm_mul,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h,one_mul]
  exact Circle.norm_coe _

theorem distance {s : ℂ} (hs : s^2 = 1) (a b : ZMod q) :
    ‖point s a-point s b‖ = chord q (steps (a-b)) := by
  have h : ‖s‖^2 = 1^2 := by rw [← norm_pow,hs,norm_one,one_pow]
  rw [point,point,← mul_sub,norm_mul,(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h,one_mul,difference]

theorem signed_ray {s : ℂ} (hs : s^2 = 1) {a b : ZMod q} (h : point s a ≠ point s b) :
    ray (point s a) (point s b) ^ 2 = -ZMod.stdAddChar (a+b) := by
  rw [ray_square (point_norm hs a) (point_norm hs b) h,point,point,AddChar.map_add_eq_mul]
  linear_combination -ZMod.stdAddChar a*ZMod.stdAddChar b*hs

theorem angles {s t : ℂ} (hs : s^2 = 1) (ht : t^2 = 1) {a a' b b' : ZMod q}
    (ha : point s a ≠ point s a') (hb : point t b ≠ point t b') :
    let u := ray (point s a) (point s a')
    let v := ray (point t b) (point t b')
    ‖u+v‖ * ‖u-v‖ = chord q (steps (a+a'-(b+b'))) := by
  dsimp only
  rw [← norm_mul,← sq_sub_sq,signed_ray hs ha,signed_ray ht hb,neg_sub_neg,norm_sub_rev,difference]

end
end CubicLifts.Spacing
