module

public import FlagResolution.UniformLimit

/-! # At the same rescaled coordinate at most one resolution can lose accuracy -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Scores

def indexSum (v a b c : ℝ) : ℤ :=
  base a ⌊v*|a|⌋₊ + base b ⌊v*|b|⌋₊ + base c ⌊v*|c|⌋₊

theorem offsets {m : ℕ} {r a b c : ℝ} (hm : 0 < m) (hr : 0 < r)
    (h : error m r a b c ≠ 0) :
    indexSum (m/r) a b c - m = -1 ∨ indexSum (m/r) a b c - m = -2 := by
  have x : |a| < r := lt_of_not_ge (fun l => h (outside hr hm l b c))
  have y : |b| < r := lt_of_not_ge (fun l => h ((swap m r a b c).trans (outside hr hm l a c)))
  have z : |c| < r := lt_of_not_ge (fun l => h ((cycle m r a b c).trans (outside hr hm l a b)))
  let i := bit hr hm x
  let j := bit hr hm y
  let k := bit hr hm z
  let w := i.offset j k
  have p : w = indexSum (m/r) a b c - m := by
    simp only [w,i,j,k,Bit.offset,bit,bucket,cell,distance,indexSum,div_mul_eq_mul_div]
  have ne : Bit.hinge w i j k ≠ max (Bit.average w i j k) 0 := by
    rw [← sub_ne_zero,← inner hr hm x y z]
    exact mul_ne_zero (by positivity) h
  have u : ¬ 0 ≤ w := fun l => ne (Bit.no_left _ _ _ _ l)
  have v : ¬ w ≤ -3 := fun l => ne (Bit.no_right _ _ _ _ l)
  omega

def radius (m : ℕ) (s t : ℝ) := (m:ℝ)*s/t

theorem disjoint {m j : ℕ} {s t a b c : ℝ} (hj : 0 < j) (h : j+3 ≤ m)
    (hs : 0 < s) (ht : 0 < t) (e : error m (radius m s t) a b c ≠ 0) :
    error j (radius j s t) a b c = 0 := by
  have hm : 0 < m := by omega
  have p (i : ℕ) (hi : 0 < i) : 0 < radius i s t := by unfold radius; positivity
  have q (i : ℕ) (hi : 0 < i) : i / radius i s t = t/s := by unfold radius; field_simp
  by_contra v
  have f := offsets hm (p _ hm) e
  have g := offsets hj (p _ hj) v
  rw [q _ hm] at f
  rw [q _ hj] at g
  omega

end FlagResolution.Phase
