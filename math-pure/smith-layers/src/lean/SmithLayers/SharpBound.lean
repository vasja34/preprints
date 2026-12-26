module

public import SmithLayers.StageWeights

@[expose] public section

noncomputable section
namespace SmithLayers.Tensor
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open SmithLayers.Integral SmithLayers.Measure SmithLayers.Weighted Finset
open scoped ENNReal

open Pascal
open scoped Classical
variable {n : ℕ}

/-- The two indicators cannot contribute at the same prime. -/
theorem individual_bound (p : Nat.Primes) (h : 3 ≤ n) :
    chargeAt n p = 0 ∨ chargeAt n p = 1 ∨ chargeAt n p = 3 := by
  rw [charges p h]
  split_ifs with a b
  · have g : p.val ∣ content (n+1) := (prime_test (by omega) p.property).mpr a
    have e : p.val ∣ eps n := by rw [parity_test (by omega),ite_eq_left b.2,b.1]
    have d := Nat.dvd_gcd g e
    rw [(eps_coprime h).gcd_eq_one] at d
    exact (p.property.not_dvd_one d).elim
  all_goals decide

theorem sharp_often (p : Nat.Primes) (N : ℕ) : ∃ n > N, 3 ≤ n ∧ chargeAt n p = 3 := by
  obtain ⟨n,t,h,e⟩ := everywhere p N
  have w := individual_bound p h
  exact ⟨n,t,h,by omega⟩

end SmithLayers.Tensor
