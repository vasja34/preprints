import SplitArithmetic.Family
import SplitArithmetic.Index

/-! One sheet, two named classes, one marked input, three actual products. -/
namespace SplitArithmetic.Seven
open Ladder

abbrev P := child 1
abbrev Q := q 1

def a : Col (Name 1) := piece (first 0)
def b : Col (Name 1) := piece (first 1)
def d : Col (Name 1) := piece base
def neutral : Col (Name 1) := piece (first 3)

theorem names : Q d = up ∧ Q (a+d) = west ∧ Q (b+d) = -up ∧ Q neutral = 0 := by
  unfold a b d neutral
  rw [map_add, map_add, weights_single, weights_single, weights_single, weights_single]
  decide

theorem three_laws (z : Plane) : Law P Q (cell z) ∧ cell z (Q (a+d)) (Q (a+d)) = z := by
  refine ⟨admissible_cell (sheet 1) (frame 1) (one_dvd _),?_⟩
  rw [names.2.1, corner_value]

theorem outcomes :
    cell (-up) (Q (a+d)) (Q (a+d)) = Q (b+d) ∧
    cell up (Q (a+d)) (Q (a+d)) = Q d ∧
    cell 0 (Q (a+d)) (Q (a+d)) = Q neutral := by
  rw [(three_laws _).2,(three_laws _).2,(three_laws _).2,names.2.2.1,names.1,names.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem multipliers :
    byClass (-up) west = ⟨0,-1,1,0⟩ ∧ byClass up west = ⟨0,-1,-1,0⟩ ∧
    byClass 0 west = ⟨0,-1,0,0⟩ := by decide

theorem plus_readings :
    det (mix (byClass (-up) west) 1 1) = 2 ∧
    det (mix (byClass up west) 1 1) = 0 ∧ det (mix (byClass 0 west) 1 1) = 1 := by decide

theorem inverse_test :
    ¬ Function.Bijective (act (mix (byClass (-up) west) 1 1)) ∧
    ¬ Function.Bijective (act (mix (byClass up west) 1 1)) ∧
    Function.Bijective (act (mix (byClass 0 west) 1 1)) := by
  simp only [is_basis]
  decide

theorem two_questions (x y : Plane) (h : x = -up ∨ x = up ∨ x = 0)
    (g : y = -up ∨ y = up ∨ y = 0) (e : x = up ↔ y = up) (o : x = 0 ↔ y = 0) :
    x = y := by
  rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> first | rfl | tauto

theorem need_two (f : Plane → Bool) :
    f (-up) = f up ∨ f (-up) = f 0 ∨ f up = f 0 := by
  cases f (-up) <;> cases f up <;> cases f 0 <;> decide

def pair (v : Plane) : Plane := (v.2+v.1,v.2-v.1)

theorem split_compare (x y : Plane) :
    pair (x+y) = pair x + pair y ∧
    pair (cell up x y) = ((pair x).1*(pair y).1,(pair x).2*(pair y).2) := by
  constructor <;> ext <;> simp [pair, cell, up] <;> ring

theorem parity_image (s t : ℤ) : (∃ x, pair x = (s,t)) ↔ 2 ∣ s-t := by
  constructor
  · rintro ⟨x,e⟩
    simp [pair] at e
    omega
  rintro ⟨k,h⟩
  exact ⟨(k,s-k),by ext <;> simp [pair]; omega⟩

theorem pair_faithful : Function.Injective pair := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  simp [pair] at e
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem split_reduced (x : Plane) (e : cell up x x = 0) : x = 0 := by
  have h := (split_compare x x).2
  rw [e] at h
  apply pair_faithful
  have w : pair (0:Plane) = 0 := by decide
  rw [w] at h ⊢
  exact Prod.ext (mul_self_eq_zero.mp (congrArg Prod.fst h.symm))
    (mul_self_eq_zero.mp (congrArg Prod.snd h.symm))

theorem split_factors :
    (up+west) ≠ 0 ∧ (up-west) ≠ 0 ∧ cell up (up+west) (up-west) = 0 := by decide

theorem dual_nil : west ≠ 0 ∧ cell 0 west west = 0 := by decide

theorem gaussian_product (x y : Plane) :
    let N := fun v : Plane => v.1^2+v.2^2
    N (cell (-up) x y) = N x * N y := by
  simp [cell,up]
  ring

theorem sum_zero (x : Plane) (h : x.1^2 + x.2^2 = 0) : x = 0 := by
  ext <;> simp <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem gaussian_domain (x y : Plane) (h : cell (-up) x y = 0) : x = 0 ∨ y = 0 := by
  have g := gaussian_product x y
  rw [h] at g
  exact (mul_eq_zero.mp (show (x.1^2+x.2^2)*(y.1^2+y.2^2)=0 by simpa using g.symm)).imp
    (sum_zero _) (sum_zero _)

end SplitArithmetic.Seven
