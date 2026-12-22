module

public import Borrowing.Geometric

@[expose] public section

/-! The last label and the unnormalized matching charge. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} [NeZero n] {d : ℝ}

def lastSlot (n : ℕ) [NeZero n] : Fin n :=
  ⟨n-1,by have := Nat.pos_of_ne_zero (NeZero.ne n); omega⟩

def neighborLoss (n : ℕ) [NeZero n] (d : ℝ) (hd : 0 ≤ d) (h : d ≤ 1/2)
    (i : Fin n) (j : Fin 2) :=
  2*geometricMass n d * (productEntry (geometric n d) (splitPair d hd h) (i,j) -
      productEntry (geometric n d) fair (adjacent n (i,j)))^2

end Borrowing
