import SplitArithmetic.Squares

/-! An explicit stop for a square-only reader. The stopping criterion
itself uses the observed count. Its proof may depend on the hidden D. -/
namespace SplitArithmetic
open Finset

def decodeRows (R w k : ℤ) :=
  0 ≤ k ∧ (2*k+1)*(2*R) ≤ w ∧ w < (2*k+3)*(2*R)

def fits (R w D : ℤ) :=
  3 ≤ D ∧ ∃ k, decodeRows R w k ∧ band D R k

variable {D R k : ℤ}

theorem decode_odd (p : 3 ≤ D) (h : 0 < R) (b : band D R k) (t : ℤ) :
    decodeRows R (squareCount t D R) k := by
  have hx := b.1
  have a : 2*k+1 < 4*R := by
    by_contra! no
    have g := mul_le_mul_of_nonneg_right p (sq_nonneg k)
    have u := b.2.1
    have f : 3*R ≤ 2*k := by omega
    nlinarith [sq_pos_of_ne_zero h.ne']
  rw [count_rows (by omega : 0 < D) h b]
  have le : (∑ _y ∈ Icc (-k) k, (2*R)) ≤
      ∑ y ∈ Icc (-k) k, (2*R + if (t*y)%2=0 then 1 else 0) :=
    sum_le_sum fun _ _ => by split <;> omega
  have ge : (∑ y ∈ Icc (-k) k, (2*R + if (t*y)%2=0 then 1 else 0)) ≤
      ∑ _y ∈ Icc (-k) k, (2*R+1) :=
    sum_le_sum fun _ _ => by split <;> omega
  have card : ((Icc (-k) k).card : ℤ) = 2*k+1 := by rw [Int.card_Icc]; omega
  rw [sum_const,nsmul_eq_mul,card] at le ge
  exact ⟨hx,le,by linarith⟩

theorem row_unique {j w : ℤ} (h : 0 < R) (a : decodeRows R w k)
    (b : decodeRows R w j) : k = j := by
  have g : 2*k+1 < 2*j+3 :=
    lt_of_mul_lt_mul_right (a.2.1.trans_lt b.2.2) (by positivity : 0 ≤ 2*R)
  have f : 2*j+1 < 2*k+3 :=
    lt_of_mul_lt_mul_right (b.2.1.trans_lt a.2.2) (by positivity : 0 ≤ 2*R)
  omega

theorem narrow {E : ℤ} (p : 3 ≤ D) (b : band D R k) (c : band E R k) (g : D < E) :
    k < 3*D := by
  by_contra! r
  have l := mul_le_mul_of_nonneg_right (show D+1 ≤ E by omega) (sq_nonneg k)
  have u := l.trans_lt (c.2.1.trans_lt b.2.2)
  have v := mul_le_mul_of_nonneg_right r b.1
  nlinarith [mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ k-1 by omega)]

theorem top_large (p : 3 ≤ D) (b : band D R k) (a : D^2 ≤ R) : 3*D ≤ k := by
  by_contra! h
  have d : 0 < D := by omega
  have f : (k+1)^2 ≤ (3*D)^2 := by nlinarith [b.1]
  have l := mul_le_mul_of_nonneg_left f d.le
  have g := b.2.2.trans_le l
  have j : (D^2)^2 ≤ R^2 := by nlinarith
  nlinarith [mul_nonneg (show 0 ≤ 4*D-9 by omega) (show 0 ≤ D^3 by positivity)]

theorem square_inverse (p : 3 ≤ D) (t : ℤ) (a : D^2 ≤ R) (E : ℤ) :
    fits R (squareCount t D R) E ↔ E = D := by
  have h : 0 < R := by nlinarith
  obtain ⟨j,b⟩ := top_exists (by omega : 0 < D) R
  have z := decode_odd p h b t
  have f := top_large p b a
  constructor
  · rintro ⟨pe,k,u,v⟩
    obtain rfl := row_unique h u z
    rcases lt_trichotomy E D with g|g|g
    · have := narrow pe v b g
      omega
    · exact g
    exact False.elim ((narrow p b v g).not_ge f)
  rintro rfl
  exact ⟨p,j,z,b⟩

theorem finite_candidates {w : ℤ} (b : decodeRows R w k) (h : 0 < R)
    (p : 1 ≤ k) (g : fits R w D) : D ≤ 4*R^2 := by
  obtain ⟨a,j,z,x⟩ := g
  obtain rfl := row_unique h z b
  exact (le_mul_of_one_le_right (by omega) (by nlinarith : 1 ≤ j^2)).trans x.2.1

theorem central_row (p : 3 ≤ D) (h : 0 < R) (u : 4*R^2 < D) (t : ℤ) :
    squareCount t D R = 2*R+1 := by
  have b : band D R 0 := ⟨le_rfl,by simp; positivity, by simpa using u⟩
  rw [count_rows (by omega : 0 < D) h b]
  simp

end SplitArithmetic
