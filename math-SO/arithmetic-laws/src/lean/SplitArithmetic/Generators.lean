import SplitArithmetic.Rectangle

/-! Choosing a normalized generator does not change the embedded ring.
The norm on coefficients and its interpretation as index. -/
namespace SplitArithmetic

def valueAt (t n : ℤ) (v : Plane) := v.1^2+t*v.1*v.2+n*v.2^2
def reduced (t n : ℤ) := (t = 0 ∨ t = 1) ∧ 1 ≤ n

theorem clear_norm (t n : ℤ) (v : Plane) :
    4*valueAt t n v = (2*v.1+t*v.2)^2+(4*n-t^2)*v.2^2 := by
  unfold valueAt
  ring

theorem norm_positive {t n : ℤ} (h : 0 < 4*n-t^2) {v : Plane} (g : v ≠ 0) :
    0 < valueAt t n v := by
  by_cases y : v.2 = 0
  · have a : v.1 ≠ 0 := fun s => g (Prod.ext s y)
    simpa [valueAt,y] using sq_pos_of_ne_zero a
  nlinarith [clear_norm t n v, mul_pos h (sq_pos_of_ne_zero y),
    sq_nonneg (2*v.1+t*v.2)]

theorem norm_index {T : Op} (h : 0 < delta T) {v : Plane} (g : v ≠ 0) :
    (indexOf (mix T v.1 v.2) : ℤ) = valueAt (trace T) (det T) v := by
  have p := norm_positive (t:=trace T) (n:=det T) h g
  have e : det (mix T v.1 v.2) = valueAt (trace T) (det T) v := det_identity _ _ _
  rw [image_index (by rw [e]; exact p.ne'), Int.natCast_natAbs, e, abs_of_pos p]

theorem shift_mix (T : Op) (r s u v : ℤ) :
    mix (mix T r s) u v = mix T (u+v*r) (v*s) := by
  apply op_ext <;> simp [mix] <;> ring

theorem generator_test {T : Op} (b : T.b ≠ 0) (r s : ℤ) :
    Generated (mix T r s) = Generated T ↔ |s| = 1 := by
  constructor
  · intro e
    have h : Generated (mix T r s) T := by rw [e]; exact .generator
    obtain ⟨p,q,hq⟩ := normal_form.mp h
    rw [shift_mix] at hq
    have g : mix T 0 1 = mix T (p+q*r) (q*s) := by
      simpa only [mix,one_mul,zero_add] using hq
    have a := ((coefficients b _ _ _ _).mp g).2
    have u : IsUnit s := isUnit_of_dvd_one ⟨q,by rw [mul_comm, ← a]⟩
    exact (abs_eq (by decide : (0:ℤ) ≤ 1)).mpr (Int.isUnit_iff.mp u)
  intro e
  have h : s*s = 1 := by
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp e with rfl|rfl <;> decide
  funext A
  apply propext
  rw [normal_form, normal_form]
  constructor
  · rintro ⟨u,v,rfl⟩
    exact ⟨_,_,shift_mix _ _ _ _ _⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨u-v*s*r,v*s, by rw [shift_mix, mul_assoc v s s, h, mul_one, sub_add_cancel]⟩

theorem delta_mix (T : Op) (r s : ℤ) : delta (mix T r s) = s^2 * delta T := by
  simp only [delta, mix, trace, det]
  ring

theorem normal_generator {T : Op} (h : 0 < delta T) :
    ∃ U, Generated U = Generated T ∧ delta U = delta T ∧ reduced (trace U) (det U) := by
  let U := mix T (-(trace T/2)) 1
  have b : Generated U = Generated T :=
    (generator_test (nonzero_corners h).1 _ _).mpr (by decide)
  have d : delta U = delta T := by simp [U,delta_mix]
  have t : trace U = trace T % 2 := by
    simp only [U,trace,mix,one_mul]
    omega
  have f : trace U = 0 ∨ trace U = 1 := by omega
  refine ⟨U,b,d,f,?_⟩
  have g := d.symm ▸ h
  unfold delta at g
  nlinarith [sq_nonneg (trace U)]

theorem same_order_many_levels {t n : ℤ} (r : reduced t n) (H : ℤ) :
    ∃ m > H, 0 < m ∧ ∃ T, permitted m T ∧ request t n T ∧ reachAll T up := by
  let x := |H|+2
  let m := poly t n x
  have h : |H| < m := by
    obtain ⟨t0|t1,a⟩ := r <;> unfold m poly x <;> rw [show t = _ by assumption] <;>
      nlinarith [abs_nonneg H,sq_nonneg |H|]
  exact ⟨m,lt_of_le_of_lt (le_abs_self _) h,lt_of_le_of_lt (abs_nonneg _) h,
    chosen t n x,dvd_refl _,chosen_request _ _ _,chosen_reaches _ _ _⟩

end SplitArithmetic
