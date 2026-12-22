module

public import CubicLifts.Digits
public import Mathlib.Data.Nat.Log

/-! A binary label on each position. The sum within any block is zero,
and no two positions in the residue class have the same label. -/

@[expose] public section
namespace CubicLifts.Binary

open Finset
abbrev Bits (d : ℕ) := Fin d → ZMod 2
abbrev Width (n : ℕ) := Nat.clog 2 n
abbrev Label (p k : ℕ) := Bits (Width p) × Bits (Width (p^k))

variable {n l p k : ℕ}

def word (x : Fin n) : Bits (Width n) := fun i => if x.val.testBit i.val then 1 else 0

theorem word_inj : Function.Injective (word (n := n)) := by
  intro x y e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < Width n
  · have g := congrFun e ⟨i,h⟩
    simp only [word] at g
    cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  · have upper : n ≤ 2^i :=
      (Nat.le_pow_clog (by decide : 1 < 2) n).trans (Nat.pow_le_pow_right (by decide) (not_lt.mp h))
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le upper),
      Nat.testBit_lt_two_pow (y.isLt.trans_le upper)]

theorem twice (x : ZMod 2) : x+x = 0 := by revert x; decide

def roll (x : Bits l) : Bits l := fun i =>
  if h : i.val+1 < l then x ⟨i.val+1,h⟩
  else if h' : 2 ≤ l then x ⟨0,by omega⟩ + x ⟨1,by omega⟩ else 0

theorem roll_inj (h : l = 0 ∨ 2 ≤ l) : Function.Injective (roll (l := l)) := by
  intro x y e
  funext i
  have h₂ : 2 ≤ l := by have := i.isLt; omega
  have step (j : ℕ) (hj : j+1 < l) : x ⟨j+1,hj⟩ = y ⟨j+1,hj⟩ := by
    have hh := congrFun e ⟨j,by omega⟩
    simpa only [roll, dite_eq_left hj] using hh
  obtain ⟨i,hi⟩ := i
  cases i with
  | succ i => exact step i hi
  | zero =>
    have hh := congrFun e ⟨l-1,by omega⟩
    simp only [roll,dite_eq_right (show ¬l-1+1 < l by omega),dite_eq_left h₂,step 0 (by omega)] at hh
    exact add_right_cancel hh

theorem roll_sum_inj (h : l = 0 ∨ 2 ≤ l) :
    Function.Injective (fun x : Bits l => x+roll x) := by
  intro x y e
  funext i
  have h₂ : 2 ≤ l := by have := i.isLt; omega
  let z : Fin l := ⟨0,by omega⟩
  have chain (j : ℕ) (hj : j < l) : x ⟨j,hj⟩ - y ⟨j,hj⟩ = x z - y z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hh := congrFun e ⟨j,by omega⟩
      simp only [Pi.add_apply,roll,dite_eq_left hj] at hh
      have he : x ⟨j+1,hj⟩ - y ⟨j+1,hj⟩ = -(x z - y z) := by
        linear_combination hh - ih (by omega)
      rw [he]
      exact neg_eq_of_add_eq_zero_left (twice _)
  have hh := congrFun e ⟨l-1,by omega⟩
  simp only [Pi.add_apply,roll,dite_eq_right (show ¬l-1+1 < l by omega),dite_eq_left h₂] at hh
  have hz : x z - y z = 0 := by
    have h3 : (3:ZMod 2) = 1 := by decide
    apply mul_left_cancel₀ (show (3:ZMod 2) ≠ 0 by rw [h3]; decide)
    unfold z at *
    linear_combination hh - chain (l-1) (by omega) - chain 1 (by omega)
  exact sub_eq_zero.mp ((chain i.val i.isLt).trans hz)

theorem width_ok (hp : 5 ≤ p) (k : ℕ) : Width (p^k) = 0 ∨ 2 ≤ Width (p^k) := by
  cases k with
  | zero => left; simp [Width]
  | succ k =>
    right
    have h : p ≤ p^(k+1) := Nat.le_self_pow (by omega) _
    by_contra! he
    have e := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
      (show Nat.clog 2 (p^(k+1)) ≤ 1 from Nat.le_of_lt_succ he)
    omega

def tag (j : Fin p) (x : Bits l) : Bits l :=
  if j.val = 0 then roll x else if j.val = 1 then x+roll x else x

def label (i : Address p k) : Label p k :=
  (word i.2 + ∑ j : Fin p, word j, tag i.2 (word i.1))

theorem label_injective (hp : 5 ≤ p) : Function.Injective (label (p := p) (k := k)) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ e
  have h : j = s := word_inj (add_right_cancel (congrArg Prod.fst e))
  subst s
  have ee : tag j (word i) = tag j (word r) := congrArg Prod.snd e
  suffices word i = word r by rw [word_inj this]
  unfold tag at ee
  split at ee
  · exact roll_inj (width_ok hp k) ee
  · split at ee
    · exact roll_sum_inj (width_ok hp k) ee
    · exact ee

variable [Fact p.Prime]

theorem odd_sum (hp : 5 ≤ p) (x : Bits l) : ∑ _ : Fin p, x = x := by
  rw [sum_const,card_univ,Fintype.card_fin]
  obtain ⟨j,hj⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  rw [hj,add_smul,one_smul,mul_smul]
  funext i
  simp [two_smul,twice]

theorem tag_sum (hp : 5 ≤ p) (x : Bits l) : ∑ j : Fin p, tag j x = 0 := by
  let u : Fin p := ⟨0,by omega⟩
  let v : Fin p := ⟨1,by omega⟩
  have e (j : Fin p) : tag j x = x + (if j = u then roll x - x else 0) +
      (if j = v then roll x else 0) := by
    simp only [tag,Fin.ext_iff,u,v]
    split
    · next hj => simp [hj]
    · split <;> simp
  simp only [e,sum_add_distrib,odd_sum hp,sum_ite_eq',mem_univ,ite_true]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
  rw [add_sub_cancel,twice]

theorem label_sum (hp : 5 ≤ p) (r : Fin (p^k)) : ∑ j : Fin p, label (r,j) = 0 := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [label,sum_add_distrib,odd_sum hp,Prod.fst_zero]
    funext i; exact twice _
  · rw [Prod.snd_sum]
    simp only [label,Prod.snd_zero]
    exact tag_sum hp (word r)

end CubicLifts.Binary
