import SplitArithmetic.Rectangle

/-! One family has a fixed determinant reading and many different
evaluation indices. It also supplies the free grid in the Reader Lab. -/
namespace SplitArithmetic

def jump (h p : ℤ) : Op := ⟨0,-h,h*p^2,0⟩

theorem jump_allowed {m h p : ℤ} (g : m ∣ h*p) : permitted m (jump h p) := by
  change m ∣ h*p^2
  rw [pow_two, ← mul_assoc]
  exact dvd_mul_of_dvd_left g _

theorem jump_data (h p : ℤ) : trace (jump h p) = 0 ∧ det (jump h p) = (h*p)^2 ∧
    compose (jump h p) (jump h p) = scalar (-(h*p)^2) := by
  refine ⟨by simp [trace,jump],?_,?_⟩
  · simp [det,jump]; ring
  apply op_ext <;> simp [jump,compose,scalar] <;> ring

theorem jump_norm (h p r s : ℤ) : det (mix (jump h p) r s) = r^2+(h*p)^2*s^2 := by
  rw [det_identity,(jump_data h p).1,(jump_data h p).2.1]
  ring

theorem jump_tile (h p x y : ℤ) : form (jump h p) (x,y) = h*((p*x)^2+y^2) := by
  simp only [area_formula, jump]
  ring

theorem tile_min {h p : ℤ} (a : 0 < h) (b : 0 < p) :
    fee (jump h p) up = h ∧ ∀ v ≠ 0, h ≤ fee (jump h p) v := by
  constructor
  · rw [up,fee,jump_tile]
    simp [abs_of_pos a]
  rintro ⟨x,y⟩ n
  have g : 1 ≤ (p*x)^2+y^2 := by
    by_cases s : x=0
    · have k : y ≠ 0 := by rintro rfl; exact n (by rw [s]; rfl)
      nlinarith [sq_pos_of_ne_zero k]
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero b.ne' s), sq_nonneg y]
  rw [fee,jump_tile]
  exact le_trans (le_mul_of_one_le_right a.le g) (le_abs_self _)

theorem jump_test {h p k : ℤ} :
    (∃ z, act (jump h p) up = k • z) ↔ k ∣ h := by
  constructor
  · rintro ⟨z,g⟩
    have a := congrArg Prod.fst g
    simp [jump,act,up] at a
    exact dvd_neg.mp ⟨z.1,a⟩
  rintro ⟨u,rfl⟩
  exact ⟨(-u,0), by ext <;> simp [jump,act,up]⟩

theorem covers_grid {h p : ℤ} (a : 0 < h) (b : 0 < p) :
    (∃ v, reachAll (jump h p) v) ↔ h = 1 := by
  constructor
  · rintro ⟨v,g⟩
    have e : fee (jump h p) v = 1 := (eval_test _ _).mp g
    have u : v ≠ 0 := by rintro rfl; simp [fee, form, wedge] at e
    have k := (tile_min a b).2 v u
    omega
  rintro rfl
  exact ⟨up, (eval_test _ _).mpr (tile_min a b).1⟩

theorem grid_member {h p x y i j : ℤ} :
    (∃ a b : ℤ, act (mix (jump h p) a b) (x,y) = (i,j)) ↔
    ∃ a b : ℤ, a*x-b*h*y=i ∧ a*y+b*h*p^2*x=j := by
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [act_mix]
  simp only [jump,act,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk,Prod.mk.injEq]
  have e : a*x+b*(0*x+ -h*y) = a*x-b*h*y := by ring
  have f : a*y+b*(h*p^2*x+0*y) = a*y+b*h*p^2*x := by ring
  rw [e,f]

end SplitArithmetic
