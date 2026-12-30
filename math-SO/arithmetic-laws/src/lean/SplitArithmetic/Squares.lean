import SplitArithmetic.Histogram

/-! A square window aligned to the unit axis. There is no floating point
test at either edge. These counts are different from disk counts. -/
namespace SplitArithmetic
open Finset

def band (D R k : ℤ) := 0 ≤ k ∧ D*k^2 ≤ 4*R^2 ∧ 4*R^2 < D*(k+1)^2
def interval (t R y : ℤ) := Icc ((1-2*R-t*y)/2) ((2*R-t*y)/2)
def drawRow (t R y : ℤ) := (interval t R y).image fun x => (x,y)
def window (t D R : ℤ) := (side D (4*R^2)).biUnion (drawRow t R)
def squareCount (t D R : ℤ) : ℤ := (window t D R).card

variable {D R k : ℤ}

theorem top_exists (p : 0 < D) (R : ℤ) : ∃ k, band D R k := by
  let s := side D (4*R^2)
  have g : 0 ∈ s := (on_side p).mpr (by simp; positivity)
  have h : s.Nonempty := ⟨0,g⟩
  let k := s.max' h
  refine ⟨k,le_max' s 0 g, (on_side p).mp (max'_mem s h), ?_⟩
  by_contra! f
  have bad : k+1 ≤ k := le_max' s _ ((on_side p).mpr f)
  omega

theorem horizontal (t R y x : ℤ) : x ∈ interval t R y ↔ |2*x+t*y| ≤ 2*R := by
  rw [interval, mem_Icc, abs_le]
  omega

theorem drawn (p : 0 < D) (t R x y : ℤ) :
    (x,y) ∈ window t D R ↔ D*y^2 ≤ 4*R^2 ∧ |2*x+t*y| ≤ 2*R := by
  rw [window, mem_biUnion]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨j,hj,g⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    exact ⟨(on_side p).mp b, (horizontal _ _ _ _).mp hj⟩
  rintro ⟨b,h⟩
  exact ⟨y,(on_side p).mpr b,mem_image.mpr ⟨x,(horizontal _ _ _ _).mpr h,rfl⟩⟩

theorem row_interval (p : 0 < D) (b : band D R k) : side D (4*R^2) = Icc (-k) k := by
  ext y
  rw [on_side p,mem_Icc]
  obtain ⟨h,u,v⟩ := b
  constructor
  · intro g
    have a : y^2 < (k+1)^2 := lt_of_mul_lt_mul_left (g.trans_lt v) p.le
    constructor <;> nlinarith
  rintro ⟨f,g⟩
  have a : y^2 ≤ k^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ k+y by omega)]
  exact (mul_le_mul_of_nonneg_left a p.le).trans u

theorem row_size (t y : ℤ) (h : 0 < R) :
    ((drawRow t R y).card : ℤ) = 2*R + (if (t*y)%2=0 then 1 else 0) := by
  rw [drawRow,card_image_of_injective _ (fun _ _ g => (Prod.mk.inj g).1), interval,Int.card_Icc]
  split <;> omega

theorem distinct_rows (s : Finset ℤ) (t R : ℤ) : (s : Set ℤ).PairwiseDisjoint (drawRow t R) := by
  intro x _ y _ g
  apply Finset.disjoint_left.mpr
  intro a h k
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  obtain ⟨v,_,e⟩ := mem_image.mp k
  exact g (Prod.mk.inj e).2.symm

theorem count_rows (p : 0 < D) (h : 0 < R) (b : band D R k) (t : ℤ) :
    squareCount t D R = ∑ y ∈ Icc (-k) k, (2*R + if (t*y)%2=0 then 1 else 0) := by
  rw [squareCount,window,row_interval p b,card_biUnion (distinct_rows _ _ _), Nat.cast_sum]
  exact sum_congr rfl fun y _ => row_size _ _ h

end SplitArithmetic
