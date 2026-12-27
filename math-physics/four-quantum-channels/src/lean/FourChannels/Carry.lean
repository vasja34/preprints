module

public import FourChannels.Powers
public import Mathlib.Data.ZMod.Defs

@[expose] public section
noncomputable section

/-! On a square of side d the d-th power gives a free shift of the first digit.
Removing a free shift of the second digit from the successor isolates a carry. -/

namespace FourChannels
open Equiv
open scoped Fin.CommRing

variable {W : Type} {n : ℕ} [NeZero n]

def successor (e : W ≃ Fin n) : Perm W := e.symm.permCongr (Equiv.addRight 1)

@[simp] theorem successor_label (e : W ≃ Fin n) (x : W) :
    e (successor e x) = e x + 1 := by
  simp [successor, Equiv.permCongr_apply, Equiv.addRight]

theorem iterate_label (e : W ≃ Fin n) (k : ℕ) (x : W) :
    e ((successor e ^ k) x) = e x + (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, successor_label, ih, Nat.cast_succ, add_assoc]

theorem single_orbit (e : W ≃ Fin n) (x y : W) :
    ∃ k : ℕ, k < n ∧ (successor e ^ k) x = y := by
  refine ⟨(e y - e x).val,(e y - e x).isLt,e.injective ?_⟩
  rw [iterate_label, Fin.natCast_eq_mk (e y - e x).isLt]
  exact add_sub_cancel _ _

abbrev Grid (d : ℕ) := Fin d × Fin d

variable {d : ℕ} [NeZero d]

def gridShift (d : ℕ) [NeZero d] : Perm (Grid d) := successor finProdFinEquiv

def moveX (t : Fin d) : Perm (Grid d) := prodCongr (Equiv.addRight t) (Equiv.refl _)
def moveY (t : Fin d) : Perm (Grid d) := prodCongr (Equiv.refl _) (Equiv.addRight t)
def exchange (d : ℕ) : Perm (Grid d) := prodComm _ _

def row (b t : Fin d) : Perm (Grid d) :=
  prodCongrLeft (fun y => if y = b then Equiv.addRight t else Equiv.refl _)

def column (a t : Fin d) : Perm (Grid d) :=
  prodCongrRight (fun x => if x = a then Equiv.addRight t else Equiv.refl _)

@[simp] theorem move_x_apply (x y t : Fin d) : moveX t (x,y) = (x+t,y) := rfl
@[simp] theorem move_y_apply (x y t : Fin d) : moveY t (x,y) = (x,y+t) := rfl
omit [NeZero d] in
@[simp] theorem exchange_apply (x y : Fin d) : exchange d (x,y) = (y,x) := rfl

@[simp] theorem row_apply (x y b t : Fin d) :
    row b t (x,y) = (if y = b then x+t else x, y) := by
  by_cases h : y = b <;> simp [row, h, Equiv.addRight]

@[simp] theorem column_apply (x y a t : Fin d) :
    column a t (x,y) = (x, if x = a then y+t else y) := by
  by_cases h : x = a <;> simp [column, h, Equiv.addRight]

theorem label_mk (x y : Fin d) :
    finProdFinEquiv (x,y) = (y.val : Fin (d*d)) + (d : Fin (d*d)) * x.val := by
  have h : y.val + d * x.val < d*d := (finProdFinEquiv (x,y)).isLt
  rw [← Nat.cast_mul, ← Nat.cast_add, Fin.natCast_eq_mk h]
  rfl

theorem carry_big (x y : Fin d) :
    finProdFinEquiv (x+1,y) = finProdFinEquiv (x,y) + (d : Fin (d*d)) := by
  rw [label_mk, label_mk]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  rw [Fin.val_add_one]
  split
  · rename_i h
    subst x
    rw [Fin.val_last, Nat.cast_zero, mul_zero, add_zero, add_assoc]
    have m := Fin.natCast_self ((n+1)*(n+1))
    rw [Nat.cast_mul] at m
    have e : ((↑(n+1 : ℕ)) * (↑n : Fin ((n+1)*(n+1)))) + ↑(n+1 : ℕ) = 0 := by
      conv_lhs => rhs; rw [← mul_one (↑(n+1 : ℕ) : Fin ((n+1)*(n+1)))]
      rw [← mul_add, ← Nat.cast_succ]
      exact m
    rw [e, add_zero]
  · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]

theorem free_shift :
    gridShift d ^ d = moveX (1 : Fin d) := by
  ext ⟨x,y⟩ : 1
  apply finProdFinEquiv.injective
  rw [move_x_apply, carry_big]
  exact iterate_label _ _ _

theorem carry_step (x y : Fin d) :
    gridShift d (x,y) = row 0 1 (x,y+1) := by
  apply finProdFinEquiv.injective
  rw [gridShift, successor_label, row_apply]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  by_cases h : y = Fin.last n
  · subst y
    have hl : Fin.last n + 1 = 0 := by ext; simp
    rw [hl, ite_eq_left (rfl : (0 : Fin (n+1)) = 0), carry_big, label_mk, label_mk, Fin.val_zero, Fin.val_last]
    push_cast
    ac_rfl
  · have hy : y + 1 ≠ 0 := by
      intro e
      have he := congrArg Fin.val e
      simp [Fin.val_add_one, h] at he
    rw [ite_eq_right hy, label_mk, label_mk, Fin.val_add_one, ite_eq_right h]
    push_cast
    ac_rfl

theorem repeated_move (k : ℕ) : moveX (1 : Fin d) ^ k = moveX (k : Fin d) := by
  induction k with
  | zero => ext ⟨x,y⟩ : 1; simp
  | succ k ih =>
    rw [pow_succ', ih]
    ext ⟨x,y⟩ : 1
    simp [add_assoc]

theorem repeated_row (b : Fin d) (k : ℕ) : row b 1 ^ k = row b (k : Fin d) := by
  induction k with
  | zero => ext ⟨x,y⟩ : 1; simp
  | succ k ih =>
    rw [pow_succ', ih]
    ext ⟨x,y⟩ : 1
    by_cases h : y = b <;> simp [h, add_assoc]

theorem lines {H : Subgroup (Perm (Grid d))} (hc : gridShift d ∈ H)
    (hw : exchange d ∈ H) :
    (∀ b t, row b t ∈ H) ∧ (∀ a t, column a t ∈ H) := by
  have hx (t : Fin d) : moveX t ∈ H := by
    have r := H.pow_mem (H.pow_mem hc d) t.val
    rwa [free_shift, repeated_move, Fin.natCast_eq_mk t.isLt] at r
  have hy (t : Fin d) : moveY t ∈ H := by
    have e : moveY t = exchange d * moveX t * exchange d := by
      ext ⟨x,y⟩ : 1
      simp
    rw [e]
    exact H.mul_mem (H.mul_mem hw (hx t)) hw
  have h0 : row (0 : Fin d) 1 ∈ H := by
    have e : row (0 : Fin d) 1 = gridShift d * moveY (-1) := by
      ext ⟨x,y⟩ : 1
      rw [Perm.mul_apply, move_y_apply, carry_step, neg_add_cancel_right]
    rw [e]
    exact H.mul_mem hc (hy _)
  have hr (b t : Fin d) : row b t ∈ H := by
    have e : row b t = moveY b * row 0 t * moveY (-b) := by
      ext ⟨x,y⟩ : 1
      simp [← sub_eq_add_neg, sub_eq_zero]
    rw [e]
    have f := H.pow_mem h0 t.val
    rw [repeated_row, Fin.natCast_eq_mk t.isLt] at f
    exact H.mul_mem (H.mul_mem (hy b) f) (hy _)
  refine ⟨hr,fun a t => ?_⟩
  have e : column a t = exchange d * row a t * exchange d := by
      ext ⟨x,y⟩ : 1
      simp
  rw [e]
  exact H.mul_mem (H.mul_mem hw (hr a t)) hw

end FourChannels
