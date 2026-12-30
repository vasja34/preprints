import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A parent is a column. The support of a nonempty forward-closed family
is the whole sheet exactly when every type reaches every other type. -/
namespace SplitArithmetic
open Matrix
abbrev Col (ι : Type) := ι → ℤ
abbrev ArrayZ (ι : Type) := Matrix ι ι ℤ

variable {ι : Type}

def piece [DecidableEq ι] (j : ι) : Col ι := Pi.single j 1

def Bag (x : Col ι) := (∀ i, 0 ≤ x i) ∧ x ≠ 0

def Binary [DecidableEq ι] (P : ArrayZ ι) := ∀ j, ∃ a b, P.col j = piece a + piece b

def Joined (P : ArrayZ ι) :=
  ∀ S : ι → Prop, (∃ i, S i) → (∀ i j, S j → 0 < P i j → S i) → ∀ i, S i

structure Sheet [DecidableEq ι] (P : ArrayZ ι) : Prop where
  two : Binary P
  reach : Joined P

def Legal (M : ArrayZ ι) := ∀ j, Bag (M.col j)
def size [Fintype ι] (x : Col ι) : ℤ := ∑ i, x i

variable {P M : ArrayZ ι} {x y : Col ι}

theorem piece_at [DecidableEq ι] (i j : ι) : piece j i = if i = j then 1 else 0 := by
  simp [piece, Pi.single_apply]

theorem piece_bag [DecidableEq ι] (i : ι) : Bag (piece i) := by
  constructor
  · intro j
    rw [piece_at]
    split <;> simp
  · intro h
    have := congrFun h i
    simp [piece_at] at this

theorem locate (b : Bag x) : ∃ i, 0 < x i := by
  by_contra! h
  exact b.2 (funext fun i => le_antisymm (h i) (b.1 i))

theorem bag_more (b : Bag x) (h : ∀ i, 0 ≤ y i) : Bag (x + y) := by
  obtain ⟨j, hj⟩ := locate b
  refine ⟨fun i => add_nonneg (b.1 i) (h i), fun f => ?_⟩
  exact (add_pos_of_pos_of_nonneg hj (h j)).ne' (congrFun f j)

variable [DecidableEq ι]

theorem split_legal (h : Binary P) : Legal P := by
  intro j
  obtain ⟨a, b, e⟩ := h j
  rw [e]
  exact bag_more (piece_bag a) (piece_bag b).1

theorem split_entry (h : Binary P) (i j : ι) : 0 ≤ P i j := (split_legal h j).1 i

variable [Fintype ι]

theorem split_size (h : Binary P) (j : ι) : ∑ i, P i j = 2 := by
  obtain ⟨a, b, e⟩ := h j
  change size (P.col j) = 2
  rw [e]
  simp [size, piece_at, Finset.sum_add_distrib]

theorem size_split (h : Binary P) (x : Col ι) : size (P *ᵥ x) = 2 * size x := by
  change ∑ i, ∑ j, P i j * x j = 2 * ∑ i, x i
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, split_size h]

theorem split_kernel [Nonempty ι] (h : Binary P) : ∃ x ≠ (0 : Col ι), P *ᵥ x = x + x := by
  have hd : (P - (1 + 1)).det = 0 := by
    refine exists_vecMul_eq_zero_iff.mp ⟨fun _ => 1, ?_, ?_⟩
    · intro g
      obtain ⟨j⟩ := ‹Nonempty ι›
      exact one_ne_zero (congrFun g j)
    · rw [vecMul_sub, vecMul_add, vecMul_one, sub_eq_zero]
      funext j
      change (∑ i, 1 * P i j) = 1 + 1
      simpa using split_size h j
  obtain ⟨z, nz, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  rw [sub_mulVec, add_mulVec, one_mulVec, sub_eq_zero] at hz
  exact ⟨z, nz, hz⟩

theorem abs_kernel (h : Binary P) (g : P *ᵥ x = x + x) :
    P *ᵥ (fun i => |x i|) = (fun i => |x i|) + (fun i => |x i|) := by
  let a : Col ι := fun i => |x i|
  have hl (i : ι) (_ : i ∈ Finset.univ) : (a + a) i ≤ (P *ᵥ a) i := by
    calc
      (a + a) i = |(P *ᵥ x) i| := by
        rw [g, Pi.add_apply, Pi.add_apply, ← two_mul, ← two_mul, abs_mul]
        simp [a]
      _ ≤ ∑ j, |P i j * x j| := Finset.abs_sum_le_sum_abs (fun j => P i j * x j) _
      _ = (P *ᵥ a) i := Finset.sum_congr rfl fun j _ => by
        rw [abs_mul, abs_of_nonneg (split_entry h i j)]
  have hs : size (a+a) = size (P *ᵥ a) := by
    rw [size_split h, two_mul]
    simp [size, Finset.sum_add_distrib]
  exact (funext fun i => (Finset.sum_eq_sum_iff_of_le hl).mp hs i (Finset.mem_univ i)).symm

theorem positive_column [Nonempty ι] (s : Sheet P) : ∃ h : Col ι, (∀ i, 0 < h i) ∧ P *ᵥ h = h + h := by
  obtain ⟨x, hn, hx⟩ := split_kernel s.two
  let a : Col ι := fun i => |x i|
  have ha : P *ᵥ a = a + a := abs_kernel s.two hx
  refine ⟨a, s.reach (fun i => 0 < a i) ?_ ?_, ha⟩
  · by_contra! no
    exact hn (funext fun i => abs_nonpos_iff.mp (no i))
  intro i j hj hij
  have hv : 0 < (P *ᵥ a) i :=
    lt_of_lt_of_le (mul_pos hij hj)
      (Finset.single_le_sum (f := fun k => P i k * a k)
        (fun k _ => mul_nonneg (split_entry s.two i k) (abs_nonneg _)) (Finset.mem_univ j))
  rw [ha, Pi.add_apply] at hv
  omega

end SplitArithmetic
