module

public import SmithEntropy.Mix

@[expose] public section
noncomputable section

/-! Signed uniform slack measures the guarantee per row of type U or W. There is no division by the number of those rows. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical
open Real
variable [Fintype R]

def sideRows := onlyL u w + onlyR u w

omit [DecidableEq R] in
theorem count_single : count (single u w) = sideRows u w := by
  unfold sideRows onlyL onlyR count
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases a : u j <;> by_cases b : w j <;> simp [a,b,single]

omit [DecidableEq R] in
theorem row_credit (t : ℝ) :
    (∑ j, if single u w j then binEntropy t else 0) = sideRows u w * binEntropy t := by
  rw [← count_single, count, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

variable {u w v}
theorem paid (p : Order u v) (q : Order w v)
    (h : Full u w v) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * log (↑(∏ i, step u v i) : ℝ) + (1-t) * log (↑(∏ i, step w v i) : ℝ) +
      sideRows u w * binEntropy t ≤ price v (input u w t) (blend t p.plan q.plan) := by
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => surplus p q h ht j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    row_credit] at e
  exact le_trans (add_le_add_left (add_le_add
      (mul_le_mul_of_nonneg_left (p.cost h.1) ht.1)
      (mul_le_mul_of_nonneg_left (q.cost h.2) (sub_nonneg.mpr ht.2))) _) e

def size (I J : Type) [Fintype I] [Fintype J] := Fintype.card I + Fintype.card J
def share (I J : Type) [Fintype I] [Fintype J] := (Fintype.card I : ℝ) / size I J

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem size_pos (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    (0:ℝ) < size I J := by
  have a := Fintype.card_pos (α:=I)
  unfold size; positivity

theorem rest (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    1 - share I J = (Fintype.card J : ℝ) / size I J := by
  rw [share,sub_eq_iff_eq_add,←add_div,add_comm]
  exact (div_self (size_pos I J).ne').symm.trans
    (by simp [size])

theorem share_range (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] :
    share I J ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (size_pos I J).le,sub_nonneg.mp
    (by rw [rest]; exact div_nonneg (Nat.cast_nonneg _) (size_pos I J).le)⟩

namespace Gluing
variable (g : Gluing I J G) [Finite G]

def charge (_g : Gluing I J G) := log (Nat.card G) / size I J

def loss (g : Gluing I J G) (u w : R → Prop) (v : Matrix R (Fin n) ℤ) :=
  log (g.totalIndex u w v) / size I J

def reserve (g : Gluing I J G) := binEntropy (share I J) - g.charge / 2

theorem charge_nonneg : 0 ≤ g.charge :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := G)))) (size_pos I J).le

theorem log_formula (h : Full u w v) :
    g.loss u w v + zeros u w * g.charge = joints u w v * g.charge +
      (share I J * log (↑(∏ i, step u v i) : ℝ) +
        (1-share I J) * log (↑(∏ i, step w v i) : ℝ)) := by
  have x := steps_pos h.1
  have y := steps_pos h.2
  have m := g.total_pos u w v h
  have z := Nat.card_pos (α:=G)
  have e : (↑(g.totalIndex u w v) : ℝ) * Nat.card G ^ zeros u w =
      (Nat.card G : ℝ) ^ joints u w v *
      ((↑(∏ i, step u v i) : ℝ) ^ Fintype.card I *
        (↑(∏ i, step w v i) : ℝ) ^ Fintype.card J) := by
    exact_mod_cast g.count_formula u w v h
  have b := congrArg Real.log e
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at b
  rw [rest, share,loss]
  simp only [charge, ←mul_div_assoc, div_mul_eq_mul_div,← add_div,b]

end Gluing
end SmithEntropy
