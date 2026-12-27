module

public import SmithEntropy.Ends

@[expose] public section
noncomputable section

/-! The determinant identity for the actual step indices, including empty matrices and redundant columns. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

theorem telescoping {a b : Fin n → ℕ} {t : ℕ → ℕ}
    (ht : ∀ i, 0 < t i) (h : ∀ i : Fin n, a i * t (i.val+1) = t i.val * b i) :
    (∏ i, a i) * t n = t 0 * ∏ i, b i := by
  have e := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Fin.prod_univ_eq_prod_range (fun k => t (k+1)),Fin.prod_univ_eq_prod_range t] at e
  have f := Finset.prod_range_succ' t n
  rw [Finset.prod_range_succ] at f
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < ∏ i ∈ Finset.range n, t i from Finset.prod_pos fun i _ => ht i)
  calc
    _ = (∏ i, a i) * ((∏ i ∈ Finset.range n, t i) * t n) := by ac_rfl
    _ = _ := by rw [f, ←mul_assoc,e];ac_rfl

def zeros [Fintype R] := count (T:=R) (fun j => ¬filled u w j)
def joints := count (both u w v)

namespace Gluing

variable [Fintype I] [Fintype J] [Fintype R] [Finite G] (g : Gluing I J G)

def totalIndex := ∏ i, g.jump u w v i

theorem count_formula (h : Full u w v) :
    g.totalIndex u w v * Nat.card G ^ zeros u w =
    Nat.card G ^ joints u w v *
      ((∏ i, step u v i) ^ Fintype.card I * (∏ i, step w v i) ^ Fintype.card J) := by
  have e := telescoping (a := g.jump u w v)
      (b := fun i => Nat.card G ^ (if both u w v i then 1 else 0 : ℕ) *
        (step u v i ^ Fintype.card I * step w v i ^ Fintype.card J))
      (g.change_pos u w v) (fun i => (g.update u w v i).trans (mul_assoc ..))
  rw [g.first_change,g.last_change u w v h, ← count_compl (filled u w),pow_add,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow,Finset.prod_pow] at e
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < Nat.card G ^ count (filled u w) from pow_pos Nat.card_pos _)
  rw [mul_left_comm]
  exact e

theorem total_pos (h : Full u w v) : 0 < g.totalIndex u w v := by
  have e := g.count_formula u w v h
  have a := steps_pos h.1
  have b := steps_pos h.2
  have pos : 0 < g.totalIndex u w v * Nat.card G ^ zeros u w := by
    rw [e];exact mul_pos (pow_pos Nat.card_pos _) (mul_pos (pow_pos a _) (pow_pos b _))
  exact Nat.pos_of_mul_pos_right pos

theorem step_pos (h : Full u w v) (i : Fin n) : 0 < g.jump u w v i := by
  have p := g.total_pos u w v h
  exact Nat.pos_of_dvd_of_pos
    (Finset.dvd_prod_of_mem (g.jump u w v) (Finset.mem_univ i)) p

theorem product_identity (h : Full u w v) (x : Order u v) (y : Order w v) :
    g.totalIndex u w v * Nat.card G ^ zeros u w =
      Nat.card G ^ joints u w v *
        ((x.block u v).det.natAbs ^ Fintype.card I * (y.block w v).det.natAbs ^ Fintype.card J) := by
  rw [g.count_formula u w v h,x.det_product h.1,y.det_product h.2]

end Gluing
end SmithEntropy
