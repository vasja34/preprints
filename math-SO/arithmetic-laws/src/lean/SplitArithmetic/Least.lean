import SplitArithmetic.Witness

/-! The least offset for a fixed positive correction, including the
case in which the signed columns already have positive entries. -/
namespace SplitArithmetic
open Finset Matrix

variable {ι : Type} [Fintype ι] [Nonempty ι]

def rowFloor (M : ArrayZ ι) (i : ι) : ℤ := univ.inf' univ_nonempty (M i)

def copies (M : ArrayZ ι) (h : Col ι) : ℤ :=
  max 0 (univ.sup' univ_nonempty fun i => -rowFloor M i / h i + 1)

theorem exact_copies (M : ArrayZ ι) (h : Col ι) (p : ∀ i, 0 < h i) (k : ℤ) :
    copies M h ≤ k ↔ 0 ≤ k ∧ ∀ i j, 0 < (M + k • pad h) i j := by
  rw [copies,max_le_iff,Finset.sup'_le_iff]
  apply and_congr_right
  intro _
  simp only [mem_univ,forall_const,Int.add_one_le_iff,Int.ediv_lt_iff_lt_mul (p _)]
  refine forall_congr' fun i => ?_
  constructor
  · intro a j
    have b : rowFloor M i ≤ M i j := inf'_le (M i) (mem_univ j)
    change 0 < M i j + k * h i
    omega
  intro a
  obtain ⟨j,_,u⟩ := exists_mem_eq_inf' univ_nonempty (M i)
  have b : 0 < M i j + k * h i := a j
  rw [rowFloor,u]
  omega


theorem least_copies (M : ArrayZ ι) (h : Col ι) (p : ∀ i, 0 < h i) :
    IsLeast {k : ℤ | 0 ≤ k ∧ ∀ i j, 0 < (M + k • pad h) i j} (copies M h) :=
  ⟨(exact_copies M h p _).mp le_rfl,fun k => (exact_copies M h p k).mpr⟩

namespace Five

def signed : ArrayZ (Fin 5) :=
  !![1,-1,0,0,-1; 3,-2,-1,0,-3; -4,3,1,0,4; 0,0,0,0,0; 0,0,0,0,0]
def doublePile : Col (Fin 5) := ![2,1,1,2,1]

theorem copies_five :
    (∀ i, 0 < doublePile i) ∧ child *ᵥ doublePile = doublePile + doublePile ∧
    copies signed doublePile = 5 ∧ signed + (5:ℤ) • pad doublePile = table := by
  have p : ∀ i, 0 < doublePile i := by decide
  have r : signed + (5:ℤ) • pad doublePile = table := by
    ext i j
    change signed i j + 5 * doublePile i = table i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨p,funext (by decide),le_antisymm ?_ ?_,r⟩
  · apply (exact_copies _ _ p _).mpr
    rw [r]
    exact ⟨by decide,checked_move.1⟩
  have u := (least_copies signed _ p).1.2 2 0
  change 0 < -4 + copies signed doublePile * 1 at u
  omega

end Five
end SplitArithmetic
