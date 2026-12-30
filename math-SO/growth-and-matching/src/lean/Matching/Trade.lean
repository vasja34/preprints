import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Matching

/-- thm:trade|Length bag for independent scale and length factors -/
theorem lengths (a b c q : ℕ) :
    [q*b,q*c,q*a].Perm [q*c,q*a,q*b] := by
  exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))

/-- thm:trade|Product bag for scales da, db, dc -/
theorem products (d a b c q : ℕ) :
    [d*a*(q*b),d*b*(q*c),d*c*(q*a)].Perm [d*a*(q*c),d*b*(q*a),d*c*(q*b)] := by
  have h : ∀ x y : ℕ, d*x*(q*y) = d*y*(q*x) := by intros; ring
  rw [h c a,h b a,h c b]
  exact ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))).symm

/-- thm:trade|Every selected length changes -/
theorem changed {a b c q : ℕ} (h : a < b) (g : b < c) (p : 0 < q) :
    q*b ≠ q*c ∧ q*c ≠ q*a ∧ q*a ≠ q*b :=
  ⟨(Nat.mul_lt_mul_of_pos_left g p).ne,(Nat.mul_lt_mul_of_pos_left (h.trans g) p).ne',
    (Nat.mul_lt_mul_of_pos_left h p).ne⟩

/-- thm:trade|Swapping two lengths forces equality -/
theorem pair {a b p q : ℕ} (ha : 0 < a) (hp : 0 < p) (hab : a ≠ b)
    (h : [a*p,b*q].Perm [a*q,b*p]) : p = q := by
  have hm : a*p ∈ [a*q,b*p] := h.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm.elim (Nat.eq_of_mul_eq_mul_left ha)
    (fun e => False.elim (hab (Nat.eq_of_mul_eq_mul_right hp e)))

/-- thm:trade|Cross-products imply rational proportionality -/
theorem common_factor {a b c u v w : ℕ} (ha : 0 < a)
    (h : a*u = b*w) (g : a*v = c*w) :
    (a+b+c)*u = b*(u+v+w) ∧ (a+b+c)*v = c*(u+v+w) ∧
    (a+b+c)*w = a*(u+v+w) := by
  have t : c*u = b*v := by
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      a*(c*u) = c*(a*u) := by ring
      _ = b*(a*v) := by rw [h,g]; ring
      _ = a*(b*v) := by ring
  constructor
  · linarith
  constructor <;> linarith

/-- thm:main|Local window bound from the last changed row and padding -/
theorem interval {H : ℕ → ℕ} (h : Monotone H) (p : ∀ i, 0 < H i)
    {r changes q cumulative : ℕ} (hcount : changes ≤ cumulative)
    (hpad : 2 ≤ changes → q ≤ r) (hbudget : cumulative ≤ H q) :
    changes ≤ H r := by
  by_cases t : 2 ≤ changes
  · exact hcount.trans (hbudget.trans (h (hpad t)))
  · have := p r
    omega

end Matching
