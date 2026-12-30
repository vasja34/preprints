import SplitArithmetic.Polynomial
import SplitArithmetic.Corner

/-! A root gives a representative with prescribed starting class. The
second shape deliberately keeps the lower-left entry fixed instead. -/
namespace SplitArithmetic

def chosen (t n x : ℤ) : Op := ⟨x,-1,poly t n x,t-x⟩
def recorded (m t n x : ℤ) : Op := ⟨x,-(poly t n x / m),m,t-x⟩
def seed (t n x : ℤ) : Plane := (t-2*x,-poly t n x)
def reachAll (T : Op) (v : Plane) := Function.Bijective (fun k : Plane => act (mix T k.1 k.2) v)

theorem chosen_request (t n x : ℤ) : request t n (chosen t n x) := by
  constructor <;> simp only [trace, det, chosen, poly] <;> ring

theorem chosen_reaches (t n x : ℤ) : reachAll (chosen t n x) up := by
  let D : Plane → Plane := fun v => (v.2+(t-x)*v.1,-v.1)
  constructor
  · intro a b h
    have g := congrArg D h
    simp [D, chosen, mix, act_up] at g
    exact Prod.ext (by grind) (by grind)
  intro v
  exact ⟨D v, by ext <;> simp [D, chosen, mix, act_up, mul_comm]⟩

theorem chosen_product (t n x : ℤ) :
    act (chosen t n x) = cell (seed t n x) (act (chosen t n x) up) := by
  rw [corner_multiplier]
  congr 1
  apply op_ext <;> simp [act_up, seed, chosen, byClass]
  ring

theorem recorded_request {m t n x : ℤ} (h : m ∣ poly t n x) :
    permitted m (recorded m t n x) ∧ request t n (recorded m t n x) := by
  refine ⟨dvd_refl m, by simp [trace, recorded], ?_⟩
  simp only [recorded, det, neg_mul, Int.ediv_mul_cancel h]
  unfold poly
  ring

theorem two_targets {t n m : ℤ} :
    (∃ T, permitted m T ∧ request t n T) ↔
      ∃ x : ℤ, m ∣ poly t n x := by
  constructor
  · rintro ⟨T, g, rfl, rfl⟩
    exact ⟨T.a, by rw [polynomial]; exact dvd_mul_of_dvd_right g _⟩
  rintro ⟨x, hx⟩
  exact ⟨chosen t n x, hx, chosen_request t n x⟩

theorem choose_whole {t n m : ℤ} :
    (∃ T, permitted m T ∧ request t n T) ↔
    (∃ T, permitted m T ∧ request t n T ∧ reachAll T up) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := two_targets.mp h
    exact ⟨chosen t n x, hx, chosen_request t n x, chosen_reaches t n x⟩
  rintro ⟨T, a, b, _⟩
  exact ⟨T, a, b⟩

theorem zero_obstruction {t n : ℤ} (hd : 0 < 4*n-t^2) :
    ¬∃ T, permitted 0 T ∧ request t n T := by
  rw [two_targets]
  rintro ⟨x, hx⟩
  exact (positive_residual hd x).ne (zero_dvd_iff.mp hx).symm

theorem residue {m x y t n : ℤ} (r : m ∣ x-y) :
    m ∣ poly t n x ↔ m ∣ poly t n y := by
  have g : poly t n x - poly t n y = (x-y)*(x+y-t) := by unfold poly; ring
  have e : m ∣ poly t n x - poly t n y := by rw [g]; exact dvd_mul_of_dvd_left r _
  exact ⟨fun h => (dvd_sub_right h).mp e, fun h => (dvd_sub_left h).mp e⟩

theorem scan {m : ℤ} (h : 0 < m) (t n : ℤ) :
    (∃ T, permitted m T ∧ request t n T) ↔
      ∃ x : ℤ, 0 ≤ x ∧ x < m ∧ m ∣ poly t n x := by
  rw [two_targets]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % m, Int.emod_nonneg _ h.ne', Int.emod_lt_of_pos _ h,
      (residue (x := x) (y := x % m) ?_).mp hx⟩
    exact ⟨x / m, by have := Int.emod_add_mul_ediv x m; omega⟩
  rintro ⟨x, _, _, h⟩
  exact ⟨x,h⟩

theorem square_test {m d : ℤ} (h : 0 < d) :
    (∃ T, permitted m T ∧ compose T T = scalar (-d)) ↔ ∃ x : ℤ, m ∣ x^2+d := by
  simp only [negative_square_iff _ h, two_targets, poly, zero_mul, sub_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P : ArrayZ ι} {q : Label ι} {m : ℤ}

theorem order_on_sheet (s : Sheet P) (d : Frame P q m) {t n x : ℤ} (h : m ∣ poly t n x) :
    Law P q (cell (seed t n x)) ∧ Strict P q (act (chosen t n x)) ∧
    request t n (chosen t n x) ∧ reachAll (chosen t n x) up ∧
    act (chosen t n x) = cell (seed t n x) (act (chosen t n x) up) :=
  ⟨admissible_cell s d (dvd_neg.mpr h), (action_test s d _).mpr h, chosen_request _ _ _,
   chosen_reaches _ _ _, chosen_product _ _ _⟩

end SplitArithmetic
