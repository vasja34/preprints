import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

namespace Hidden

variable {n r : Type} [Fintype n] [Fintype r]

/-- sec:pair|A stationary correction lifts every even action -/
theorem even_lift [DecidableEq r] (P : Matrix n n ℤ) (q : Matrix r n ℤ) (k : Matrix n r ℤ)
    (right : P * k = k) (left : q * P = q) (twice : q * k = 1 + 1)
    (A : Matrix r r ℤ) :
    P * (k * A * q) = (k * A * q) * P ∧ q * (k * A * q) = (A + A) * q := by
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,right,Matrix.mul_assoc (k * A) q P,left]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,twice,Matrix.add_mul,Matrix.one_mul]

/-- sec:pair|Evenness of the action commutator after precomposition by the quotient map -/
theorem transfer (B R U M : Matrix n n ℤ) (q : Matrix r n ℤ)
    (N T : Matrix r r ℤ) (bm : B * M = M * B)
    (rm : R * M = M * R) (cert : B * (U + U) = B * R)
    (hu : q * U = N * q) (hm : q * M = T * q)
    (mark : ∀ X : Matrix n n ℤ, B * X = 0 → ∃ Z, q * X = Z + Z) :
    ∃ Z, (T * N - N * T) * q = Z + Z := by
  have eq : B * (M * (U + U) - (U + U) * M) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,bm,Matrix.mul_assoc,cert,
        ← Matrix.mul_assoc B (U + U) M,cert,Matrix.mul_assoc,rm,
        ← Matrix.mul_assoc B M,bm,Matrix.mul_assoc,sub_self]
  have hz : B * (M * U - U * M) = 0 := by
    rw [Matrix.mul_add,Matrix.add_mul,show M*U+M*U-(U*M+U*M) =
      (M*U-U*M)+(M*U-U*M) by abel,Matrix.mul_add] at eq
    ext i j
    have h := congrArg (fun X : Matrix n n ℤ => X i j) eq
    simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢
    omega
  obtain ⟨Z,h⟩ := mark _ hz
  refine ⟨Z,?_⟩
  rw [Matrix.mul_sub,← Matrix.mul_assoc,hm,Matrix.mul_assoc,hu,
      ← Matrix.mul_assoc q U,hu,Matrix.mul_assoc N,hm,
      ← Matrix.mul_assoc T,← Matrix.mul_assoc N,← Matrix.sub_mul] at h
  exact h

/-- sec:pair|Commutation and projection after the exact division by two -/
theorem signed_lift [DecidableEq r] (P M : Matrix n n ℤ) (q l : Matrix r n ℤ) (k s : Matrix n r ℤ)
    (A : Matrix r r ℤ) (right : P * k = k) (left : q * P = q)
    (minusR : P * s = -s) (minusL : l * P = -l)
    (twice : q * k = 1 + 1) (vanish : q * s = 0)
    (cert : M + M = k * A * q + s * A * l) :
    P * M = M * P ∧ q * M = A * q := by
  obtain ⟨comm,proj⟩ := even_lift P q k right left twice A
  have aux : P * (s*A*l) = (s*A*l)*P := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,minusR,Matrix.mul_assoc (s*A) l P,minusL,
        Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg]
  have c : P * (M+M) = (M+M) * P := by
    rw [cert,Matrix.mul_add,comm,aux,Matrix.add_mul]
  have p : q * (M+M) = A*q+A*q := by
    rw [cert,Matrix.mul_add,proj,← Matrix.mul_assoc q (s*A),← Matrix.mul_assoc q s,
        vanish,Matrix.zero_mul,Matrix.zero_mul,add_zero,Matrix.add_mul]
  rw [Matrix.mul_add,Matrix.add_mul] at c
  rw [Matrix.mul_add] at p
  constructor
  · ext i j
    have h := congrArg (fun X : Matrix n n ℤ => X i j) c
    simp only [Matrix.add_apply] at h
    omega
  · ext i j
    have h := congrArg (fun X : Matrix r n ℤ => X i j) p
    simp only [Matrix.add_apply] at h
    omega

end Hidden
