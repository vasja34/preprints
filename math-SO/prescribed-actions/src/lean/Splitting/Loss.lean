import Std

namespace Splitting.Loss

theorem growth (u v a b : Nat) (hu : v ≤ u) (h : a ≤ b) :
    u^a*v^b ≤ v^a*u^b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add, Nat.pow_add]
  calc
    _ = u^a*v^a*v^d := by ac_rfl
    _ ≤ u^a*v^a*u^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu d)
    _ = _ := by ac_rfl

theorem loop_cost (l q : Nat) (hq : q ≤ l) :
    6^(3*l)*2^l*10^q ≤ 5^(3*l)*5^l*7^q := by
  have h : (6^3*2*10)^l ≤ (5^3*5*7)^l := Nat.pow_le_pow_left (by decide) _
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at h
  rw [Nat.pow_mul,Nat.pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a:=7) (n:=l) (by decide))
  calc
    _ = (6^3)^l*2^l*(10^q*7^l) := by ac_rfl
    _ ≤ (6^3)^l*2^l*(7^q*10^l) :=
      Nat.mul_le_mul_left _ (growth 10 7 q l (by decide) hq)
    _ = ((6^3)^l*2^l*10^l)*7^q := by ac_rfl
    _ ≤ ((5^3)^l*5^l*7^l)*7^q := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem absorb (c e l q : Nat) (he : c ≤ e+3*l+1) (hq : q ≤ l) :
    6^c*5^e*2^l*10^q*5 ≤ 5^c*6^e*5^l*7^q*6 := by
  have h := growth 6 5 c (e+3*l+1) (by decide) he
  simp only [Nat.pow_add,Nat.pow_one] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (a:=5) (n:=3*l) (by decide))
  calc
    _ = (6^c*(5^e*5^(3*l)*5))*(2^l*10^q) := by ac_rfl
    _ ≤ (5^c*(6^e*6^(3*l)*6))*(2^l*10^q) := Nat.mul_le_mul_right _ h
    _ = (5^c*6^e*6)*(6^(3*l)*2^l*10^q) := by ac_rfl
    _ ≤ (5^c*6^e*6)*(5^(3*l)*5^l*7^q) := Nat.mul_le_mul_left _ (loop_cost l q hq)
    _ = _ := by ac_rfl

theorem disjoint_sources (s : Nat) (h : s*s ≤ 3*s) : s ≤ 3 := by
  by_cases hs : s = 0
  · omega
  · exact Nat.le_of_mul_le_mul_right h (by omega)

theorem depth_budget (b k s h d f g : Nat) (hk : b^d ≤ k) (hs : b^f ≤ s)
    (hh : b^g ≤ h) : b^(2*d+2*f+g) ≤ k*s*(k*s*h) := by
  have a := Nat.mul_le_mul hk hs
  have c := Nat.mul_le_mul a (Nat.mul_le_mul a hh)
  calc
    _ = b^(d+f+(d+f+g)) := by rw [show 2*d+2*f+g = d+f+(d+f+g) by omega]
    _ = b^d*b^f*(b^d*b^f*b^g) := by simp only [Nat.pow_add]
    _ ≤ _ := c

end Splitting.Loss
