import Splitting.ActionLaw
import Splitting.Record
import Splitting.Cutoffs
namespace Splitting.Actions.Witness
/- A prime specified by the elementary modular inverse criterion. -/
structure PrimeBlock (p : Int) : Prop where
  large : 2 < p
  inverse : ∀ x : Int, ¬ p ∣ x → ∃ u v : Int, u*x + p*v = 1

variable {p a x y : Int} {b h : Nat}

theorem three : PrimeBlock 3 := by
  refine ⟨by decide, ?_⟩
  intro u hu
  by_cases c : u % 3 = 1
  · exact ⟨1, -(u / 3), by omega⟩
  · exact ⟨-1, u / 3 + 1, by omega⟩

theorem power_le (p : Int) (hb : b ≤ h) : p^b ∣ p^h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact ⟨p^d, Int.pow_add ..⟩

theorem first_digit (p : Int) (hb : 0 < b) : p ∣ p^b := by
  simpa only [Int.pow_one] using power_le p (show 1 ≤ b from hb)

theorem PrimeBlock.two (pr : PrimeBlock p) : ¬ p ∣ 2 := by
  intro h2
  have := pr.large
  have := Int.le_of_dvd (by decide : (0:Int) < 2) h2
  omega

theorem PrimeBlock.not_one (pr : PrimeBlock p) : ¬ p ∣ 1 := by
  intro h1
  have := pr.large
  have := Int.le_of_dvd (by decide : (0:Int) < 1) h1
  omega

theorem PrimeBlock.nz (pr : PrimeBlock p) : p ≠ 0 := by have := pr.large; omega

theorem PrimeBlock.inv (pr : PrimeBlock p) (hx : ¬ p ∣ x) (n : Nat) :
    ∃ u v : Int, u*x + p^n*v = 1 := by
  obtain ⟨e, f, hf⟩ := pr.inverse _ hx
  induction n with
  | zero => exact ⟨0,1,by simp⟩
  | succ n ih =>
    obtain ⟨c,k,hk⟩ := ih
    refine ⟨c+p^n*k*e,k*f,?_⟩
    rw [Int.pow_succ]
    calc
      _ = c*x+p^n*k*(e*x+p*f) := by grind
      _ = 1 := by rw [hf,Int.mul_one,hk]

theorem PrimeBlock.strip (pr : PrimeBlock p) (hx : ¬ p ∣ x) (d : p^b ∣ x*y) :
    p^b ∣ y := by
  obtain ⟨u,v,k⟩ := pr.inv hx b
  obtain ⟨w,hw⟩ := d
  exact ⟨u*w+v*y, by grind⟩

theorem PrimeBlock.mul (pr : PrimeBlock p) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) :
    ¬ p ∣ x*y := by
  intro e
  apply hy
  rw [← Int.pow_one p] at e ⊢
  exact pr.strip hx e

theorem PrimeBlock.solve (pr : PrimeBlock p) (hx : ¬ p ∣ x) (z : Int) (n : Nat) :
    ∃ t : Int, p^n ∣ z+x*t := by
  obtain ⟨u,v,hv⟩ := pr.inv hx n
  exact ⟨-u*z, v*z, by grind⟩

def World (p a : Int) (b : Nat) (A : SixMatrix) : Prop :=
  p^b ∣ A.x - A.w ∧ p^b ∣ A.y + p*a*A.z

theorem shallow {A : SixMatrix} (hb : b ≤ h) (w : World p a h A) :
    World p a b A :=
  ⟨Int.dvd_trans (power_le p hb) w.1,Int.dvd_trans (power_le p hb) w.2⟩

theorem one_transfer {A : SixMatrix} (u : Int) (w : World p a 1 A) :
    World p u 1 A := by
  rcases w with ⟨x,v,hv⟩
  rw [Int.pow_one] at hv
  exact ⟨x, v+(u-a)*A.z, by rw [Int.pow_one]; grind⟩

theorem preserve_mod {A B : SixMatrix} (h : SixCongruent (p^b) A B)
    (w : World p a b B) : World p a b A := by
  rcases h with ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩,⟨u,hu⟩⟩
  rcases w with ⟨⟨v,hv⟩,⟨k,hk⟩⟩
  exact ⟨⟨r-u+v,by grind⟩,⟨s+p*a*t+k,by grind⟩⟩

theorem congr_trans {A B C : SixMatrix} (h : SixCongruent p A B)
    (g : SixCongruent p B C) : SixCongruent p A C := by
  have aux : ∀ x y z : Int, p ∣ x-y → p ∣ y-z → p ∣ x-z := by
    rintro x y z ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,by grind⟩
  exact ⟨aux _ _ _ h.1 g.1,aux _ _ _ h.2.1 g.2.1,aux _ _ _ h.2.2.1 g.2.2.1,
    aux _ _ _ h.2.2.2 g.2.2.2⟩

theorem lift_diagonal {r s : Int} (A : SixMatrix) (h : p^b ∣ r*s-1)
    (hd : World p a b (forkConj (forkDiag r s) A)) :
    World p a b (forkConj (forkLift r s) A) := by
  obtain ⟨k,hk⟩ := h
  have c : SixCongruent (p^b) (forkLift r s) (forkDiag r s) := by
    simp only [SixCongruent, forkLift, forkDiag]
    exact ⟨⟨-r*k,by grind⟩,⟨k,by grind⟩,⟨-k,by grind⟩,⟨0,by grind⟩⟩
  exact preserve_mod (congr_trans
    (fork_congr_right (fork_congr_right c A) (forkAdj (forkLift r s)))
    (fork_congr_left (fork_congr_adj c) (sixMul (forkDiag r s) A))) hd

end Splitting.Actions.Witness
