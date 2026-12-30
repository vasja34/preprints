import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Int.Parity

namespace Observables

def quarter (x y : ℤ) := (-y,x)
def golden (x y : ℤ) := (y,x+y)

theorem turns (x y : ℤ) : quarter (quarter x y).1 (quarter x y).2 = (-x,-y) := rfl

theorem growth_action (x y : ℤ) :
    golden (golden x y).1 (golden x y).2 = (y+x,(x+y)+y) := by
  simp [golden,add_comm]

theorem conjugate_signs (x y : ℤ) :
    (x^2-y^2 = -1 ∧ 2*x*y = 0) ↔ x = 0 ∧ (y = 1 ∨ y = -1) := by
  constructor
  · rintro ⟨e,f⟩
    rcases mul_eq_zero.mp f with h|h
    · have z : x = 0 := by omega
      subst x
      have s : (y-1)*(y+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp s with h|h <;> omega
    · subst y
      nlinarith
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num

def admitted (a : ℤ) (b : ℕ) (x y z w : ℤ) :=
  (3:ℤ)^b ∣ x-w ∧ (3:ℤ)^b ∣ y+3*a*z

def squares (n x y z w : ℤ) :=
  x*x+y*z = -(n^2) ∧ x*y+y*w = 0 ∧ z*x+w*z = 0 ∧ z*y+w*w = -(n^2)

theorem opposite_diagonal {n x y z w : ℤ} (hn : 0 < n) (hs : squares n x y z w) :
    w = -x := by
  have p : (x+w)*y = 0 := by linarith [hs.2.1]
  rcases mul_eq_zero.mp p with h|h
  · omega
  · have := hs.1
    subst y
    nlinarith

theorem three_prime : Prime (3:ℤ) := by norm_num; decide

theorem depth_step (a : ℤ) (ha : ¬ 3 ∣ a) (b : ℕ) (n x z q : ℤ)
    (hx : (3:ℤ)^b ∣ x)
    (e : n^2 + x^2 = 3*a*z^2 - 3^b*q*z) : (3:ℤ)^b ∣ n := by
  induction b generalizing n x z with
  | zero => simp
  | succ b ih =>
    rw [pow_succ (3:ℤ) b] at hx e ⊢
    obtain ⟨c,rfl⟩ := hx
    have dn : 3 ∣ n^2 := by
      use a*z^2 - 3^b*q*z - 3*(3^b*c)^2
      linarith
    obtain ⟨d,rfl⟩ := three_prime.dvd_of_dvd_pow dn
    by_cases hb : b = 0
    · simp [hb]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
    rw [pow_succ (3:ℤ) i] at e ⊢
    have dz : 3 ∣ a*z^2 := by
      use d^2 + (3^i*3*c)^2 + 3^i*q*z
      linarith
    obtain ⟨l,rfl⟩ := three_prime.dvd_of_dvd_pow ((three_prime.dvd_or_dvd dz).resolve_left ha)
    obtain ⟨m,hm⟩ := ih d (3^(i+1)*c) l (dvd_mul_right _ _) (by rw [pow_succ (3:ℤ) i]; linarith)
    exact ⟨m,by rw [hm,pow_succ];ring⟩

theorem square_test {a n : ℤ} (ha : ¬ 3 ∣ a) (b : ℕ) (hn : 0 < n) :
    (∃ x y z w, admitted a b x y z w ∧ squares n x y z w) ↔ (3:ℤ)^b ∣ n := by
  constructor
  · rintro ⟨x,y,z,w,⟨h,g⟩,s⟩
    have hw := opposite_diagonal hn s
    have hx : (3:ℤ)^b ∣ 2*x := by convert h using 1; omega
    have hd : (3:ℤ)^b ∣ x := by
      exact (show IsCoprime ((3:ℤ)^b) 2 from
        (show IsCoprime (3:ℤ) 2 from ⟨1,-1,by norm_num⟩).pow_left).dvd_of_dvd_mul_left hx
    obtain ⟨q,hq⟩ := g
    apply depth_step a ha b n x z q hd
    linarith [congrArg (fun v => v*z) hq,s.1]
  · rintro ⟨d,hd⟩
    refine ⟨0,-n,n,0,⟨by simp,?_⟩,?_⟩
    · exact ⟨-d+3*a*d,by rw [hd];ring⟩
    · simp [squares,pow_two]

end Observables
