module

public import SmithEntropy.Examples

@[expose] public section
noncomputable section

/-! For two lines the common index bound is sixteen. At its upper endpoint just the fourth binary layer certifies the group. -/

namespace SmithEntropy.Examples

open Layers Finset
open Escape (two)

theorem counts : Nat.primeCounting 16 = 6 ∧ (grid 16).card = 10 := by
  decide

theorem identify : Certifies 16 1 (declared two 4) {(two,3)} := by
  intro y h e
  have z : y (two,3) = 1 := by
    simpa [declared] using (e _ (mem_singleton_self _)).symm
  let x := declared two 4
  have le : x ≤ y := by
    rintro ⟨p,k⟩
    simp only [x,declared]
    split
    · rename_i he
      obtain ⟨rfl,l⟩ := he
      exact z.ge.trans (h.down two (show k ≤ 3 by omega))
    · exact Nat.zero_le _
  have val : order 16 x = 16 := by
    have small := (cyclic (p:=two) (B:=16) (k:=4) (by decide) (by decide : 0 < 1)).budget (grid 16)
    have bp := (cyclic (p:=two) (B:=16) (k:=4) (by decide) (by decide : 0 < 1)).cost_le (takes two 4)
    rw [first_cost] at bp
    exact le_antisymm small bp
  funext q
  rcases (le q).eq_or_lt with e|e
  · exact e
  have b := affordable_growth h le e
  rw [val] at b
  have := q.1.property.two_le
  omega

end SmithEntropy.Examples
