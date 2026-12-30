import Std

/-! Explicit external coordinates for a stable record. -/
namespace Observations

theorem least_witness {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ r, P r ∧ ∀ s, P s → r ≤ s := by
  obtain ⟨n,p⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,l,p'⟩ := e
      exact ih m l p'
    exact ⟨n,p,fun s u => Nat.le_of_not_lt (fun l => e ⟨s,l,u⟩)⟩

namespace Periods
variable {β : Type} {f : Int → β} {x y r : Int}

def Translates (f : Int → β) := ∀ x y, f x = f y → ∀ z, f (x+z) = f (y+z)

theorem difference (a : Translates f) : f x = f y ↔ f (x-y) = f 0 := by
  constructor
  · intro h
    simpa only [Int.sub_eq_add_neg,Int.add_right_neg] using a x y h (-y)
  intro h
  simpa only [Int.sub_add_cancel,Int.zero_add] using a _ _ h y

theorem positive (a : Translates f) (e : f x = f y) (b : y < x) :
    ∃ n : Nat, 0 < n ∧ f n = f 0 := by
  exact ⟨(x-y).toNat,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact (difference a).mp e⟩

theorem add_period (a : Translates f) (p : f r = f 0) (x : Int) :
    f (x+r) = f x := by simpa only [Int.add_comm r x,Int.zero_add] using a r 0 p x

theorem skip_period (a : Translates f) (p : f r = f 0) (x z : Int) :
    f (x+r*z) = f x := by
  have d (u : Int) (n : Nat) : f (u+r*n) = f u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,← Int.add_assoc,add_period a p,ih]
  cases z with
  | ofNat n => exact d x n
  | negSucc n =>
    have h := d (x-r*(↑n+1)) (n+1)
    rw [Int.natCast_succ,Int.sub_add_cancel] at h
    rw [Int.negSucc_eq,Int.mul_neg,← Int.sub_eq_add_neg]
    exact h.symm

theorem remainder (a : Translates f) (p : f r = f 0) (x : Int) :
    f (x%r) = f x := by
  have h := skip_period a p (x%r) (x/r)
  rw [Int.emod_add_mul_ediv] at h
  exact h.symm

theorem orbit (a : Translates f) :
    (∀ x y, f x = f y ↔ x = y) ∨
    ∃ r : Nat, 0 < r ∧ ∀ x y, f x = f y ↔ x % r = y % r := by
  by_cases h : ∃ n : Nat, 0 < n ∧ f n = f 0
  · obtain ⟨r,⟨d,p⟩,b⟩ := least_witness h
    right
    refine ⟨r,d,fun x y => ?_⟩
    constructor
    · intro e
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      let n := (x-y) % r
      have u : 0 ≤ n := Int.emod_nonneg _ (by omega)
      have l : n < r := Int.emod_lt_of_pos _ (by omega)
      have f0 : f n = f 0 := (remainder a p _).trans ((difference a).mp e)
      by_cases zero : n = 0
      · exact zero
      have z := b n.toNat ⟨by omega,by rw [Int.toNat_of_nonneg u]; exact f0⟩
      omega
    intro e
    exact (remainder a p x).symm.trans ((congrArg f e).trans (remainder a p y))
  left
  intro x y
  refine ⟨fun e => ?_,congrArg f⟩
  by_cases l : y < x
  · exact False.elim (h (positive a e l))
  by_cases g : x < y
  · exact False.elim (h (positive a e.symm g))
  omega

end Periods
end Observations
