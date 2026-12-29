module

public import CopulaIntervals.Repairs

@[expose] public section
namespace OrderSeven
open Prefix

set_option maxHeartbeats 1400000 in
theorem closed_pins {a b : Table} (f : Grid ℝ) (hf : RealCopula 7 f)
    (h : Within 7 a b f) (n : ¬Opens a b) : Pins f := by
  simp only [Opens, not_or] at n
  obtain ⟨n11,n14,n22,n23,n32,n34,n36,n41,n43,n45,n54,n55,n63,n66,nleft,nright⟩ := n
  have c11 : f 1 1 ≤ 0 := by
    apply (h 1 1 (by decide) (by decide)).2.trans
    exact_mod_cast (by omega : b 1 1 ≤ 0)
  have c14 : (1:ℝ) ≤ f 1 4 := by
    apply le_trans _ (h 1 4 (by decide) (by decide)).1
    exact_mod_cast (by omega : 1 ≤ a 1 4)
  have c22 : (1:ℝ) ≤ f 2 2 := by
    apply le_trans _ (h 2 2 (by decide) (by decide)).1
    exact_mod_cast (by omega : 1 ≤ a 2 2)
  have c23 : f 2 3 ≤ 1 := by
    apply (h 2 3 (by decide) (by decide)).2.trans
    exact_mod_cast (by omega : b 2 3 ≤ 1)
  have c32 : f 3 2 ≤ 1 := by
    apply (h 3 2 (by decide) (by decide)).2.trans
    exact_mod_cast (by omega : b 3 2 ≤ 1)
  have c34 : (2:ℝ) ≤ f 3 4 := by
    apply le_trans _ (h 3 4 (by decide) (by decide)).1
    exact_mod_cast (by omega : 2 ≤ a 3 4)
  have c36 : (3:ℝ) ≤ f 3 6 := by
    apply le_trans _ (h 3 6 (by decide) (by decide)).1
    exact_mod_cast (by omega : 3 ≤ a 3 6)
  have c41 : (1:ℝ) ≤ f 4 1 := by
    apply le_trans _ (h 4 1 (by decide) (by decide)).1
    exact_mod_cast (by omega : 1 ≤ a 4 1)
  have c43 : (2:ℝ) ≤ f 4 3 := by
    apply le_trans _ (h 4 3 (by decide) (by decide)).1
    exact_mod_cast (by omega : 2 ≤ a 4 3)
  have c45 : f 4 5 ≤ 3 := by
    apply (h 4 5 (by decide) (by decide)).2.trans
    exact_mod_cast (by omega : b 4 5 ≤ 3)
  have c54 : f 5 4 ≤ 3 := by
    apply (h 5 4 (by decide) (by decide)).2.trans
    exact_mod_cast (by omega : b 5 4 ≤ 3)
  have c55 : (4:ℝ) ≤ f 5 5 := by
    apply le_trans _ (h 5 5 (by decide) (by decide)).1
    exact_mod_cast (by omega : 4 ≤ a 5 5)
  have c63 : (3:ℝ) ≤ f 6 3 := by
    apply le_trans _ (h 6 3 (by decide) (by decide)).1
    exact_mod_cast (by omega : 3 ≤ a 6 3)
  have c66 : f 6 6 ≤ 5 := by
    apply (h 6 6 (by decide) (by decide)).2.trans
    exact_mod_cast (by omega : b 6 6 ≤ 5)

  have both : f 3 4 + f 4 3 ≤ 4 := by
    have left : f 3 4 ≤ 2 := by
      by_contra! big
      have t := hf.2 3 5 2 4 (by decide) (by decide) (by decide) (by decide)
      have l : (a 5 2 : ℝ) < 2 := by
        linarith only [t, c54, c32, big, (h 5 2 (by decide) (by decide)).1]
      have u : (2:ℝ) < b 3 4 := big.trans_le (h 3 4 (by decide) (by decide)).2
      have p : a 5 2 < 2 := by exact_mod_cast l
      have q : 2 < b 3 4 := by exact_mod_cast u
      exact nright ⟨by omega, by omega⟩
    have right : f 4 3 ≤ 2 := by
      by_contra! big
      have t := hf.2 2 4 3 5 (by decide) (by decide) (by decide) (by decide)
      have l : (a 2 5 : ℝ) < 2 := by
        linarith only [t, c45, c23, big, (h 2 5 (by decide) (by decide)).1]
      have u : (2:ℝ) < b 4 3 := big.trans_le (h 4 3 (by decide) (by decide)).2
      have p : a 2 5 < 2 := by exact_mod_cast l
      have q : 2 < b 4 3 := by exact_mod_cast u
      exact nleft ⟨by omega, by omega⟩
    linarith only [left, right]
  have x22 := hf.2 1 2 1 2 (by decide) (by decide) (by decide) (by decide)
  have x23 := hf.2 1 2 2 3 (by decide) (by decide) (by decide) (by decide)
  have x24 := hf.2 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have x32 := hf.2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
  have x34 := hf.2 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
  have x42 := hf.2 3 4 1 2 (by decide) (by decide) (by decide) (by decide)
  have x43 := hf.2 3 4 2 3 (by decide) (by decide) (by decide) (by decide)
  have x44 := hf.2 3 4 3 4 (by decide) (by decide) (by decide) (by decide)
  have x45 := hf.2 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
  have x46 := hf.2 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have x54 := hf.2 4 5 3 4 (by decide) (by decide) (by decide) (by decide)
  have x56 := hf.2 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
  have x64 := hf.2 5 6 3 4 (by decide) (by decide) (by decide) (by decide)
  have x65 := hf.2 5 6 4 5 (by decide) (by decide) (by decide) (by decide)
  have x66 := hf.2 5 6 5 6 (by decide) (by decide) (by decide) (by decide)

  have nonnegative :
      f 3 6 - f 4 5 - f 5 4 + f 5 5 + f 6 3 - f 6 6 ≤
      f 1 1 - f 1 4 - f 2 2 + f 2 3 + f 3 2 - f 4 1 := by
    linarith only [x22,x23,x24,x32,x34,x42,x43,x44,x45,x46,x54,x56,x64,x65,x66]
  unfold Pins
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩ <;>
    linarith only [c11,c14,c22,c23,c32,c34,c36,c41,c43,c45,c54,c55,c63,c66,both,nonnegative]

theorem repair_test (a b : Table) (h : Encloses a b) :
    HasPermutation a b ↔ Opens a b := by
  constructor
  · rintro ⟨p,hp,w⟩
    by_contra n
    have r := perm_counts p hp
    have t := pinned_value r (closed_pins _ r w n)
    unfold counts at t
    have x : 2 * count p 3 3 = 3 := by exact_mod_cast t
    omega
  exact repair_words a b h

theorem remaining_parameters {a b : Table} (h : Encloses a b)
    (bad : ¬HasPermutation a b) (f : Grid ℝ) :
    RealCopula 7 f ∧ Within 7 a b f ↔ InSquare f ∧ Within 7 a b f := by
  constructor
  · rintro ⟨r,w⟩
    have closed := mt (repair_test a b h).mpr bad
    exact ⟨square_necessary _ r (closed_pins f r w closed), w⟩
  · rintro ⟨s,w⟩
    exact ⟨((square_exact f).mpr s).1, w⟩

end OrderSeven
