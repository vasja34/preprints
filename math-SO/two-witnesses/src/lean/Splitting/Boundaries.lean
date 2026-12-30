import Splitting.ScaleCount
import Splitting.LinkedSix
namespace Splitting.Actions.Witness
open Cutoffs ActionLaw

/-- A second genuine parameter set, independently of the worked mark 27. -/
theorem seven : PrimeBlock 7 := by
  refine ⟨by decide, ?_⟩
  intro x hx
  have e : x%7=1 ∨ x%7=2 ∨ x%7=3 ∨ x%7=4 ∨ x%7=5 ∨ x%7=6 := by omega
  rcases e with k|k|k|k|k|k
  · exact ⟨1,-(x/7),by omega⟩
  · exact ⟨4,-4*(x/7)-1,by omega⟩
  · exact ⟨5,-5*(x/7)-2,by omega⟩
  · exact ⟨2,-2*(x/7)-1,by omega⟩
  · exact ⟨3,-3*(x/7)-2,by omega⟩
  · exact ⟨-1,x/7+1,by omega⟩

def other (s : Bool) : Int := if s then 1 else 3

theorem directions7 : Directions 7 other := by
  constructor
  · intro s;cases s <;> decide
  · intro s;cases s <;> decide
  intro s z
  have hr : z%7=0 ∨ z%7=1 ∨ z%7=2 ∨ z%7=3 ∨ z%7=4 ∨ z%7=5 ∨ z%7=6 := by omega
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod, Int.mul_emod (other (!s)) z]
  cases s <;> rcases hr with he|he|he|he|he|he|he <;> rw [he] <;> decide

theorem other_heights (h : Nat) (hh : 0 < h) : Spectrum 7 other h :=
  spectrum seven directions7 hh

theorem information_loss (a : Int) (ha : ¬ 3 ∣ a) (b : Nat) (hb : 0 < b) :
    (∀ T, World 3 a b T → Record.Preserves T) ∧
    (∀ v w, Record.Reaches a b v w ↔ ∃ T, Record.Preserves T ∧ sixAct T v = w) ∧
    (∃ T, Record.Preserves T ∧ ¬ World 3 a b T) := by
  refine ⟨fun _ t => Record.preserves (a:=a) hb t,Record.response_iff ha hb,
    ⟨1,0,0,0⟩,by unfold Record.Preserves;decide,?_⟩
  intro t
  exact three.not_one (Int.dvd_trans (first_digit 3 hb) t.1)

/-- Duplicate directions collapse every profile to agreement at each depth. -/
theorem repeated_direction (p a : Int) (h : Nat) (P : Profile)
    (e : AnyArity p (fun _ => a) h P) (i : Nat) : P true i ↔ P false i := by
  obtain ⟨n,q,rfl⟩ := e
  exact Iff.rfl

theorem cannot_drop_apart :
    ¬ AnyArity 3 (fun _ => 1) 3 (cut (2,1)) ∧ AnyArity 3 branch 3 (cut (2,1)) := by
  constructor
  · intro e
    exact (by decide : ¬ (0 < 2 ∧ 2 ≤ (1:Nat))) ((repeated_direction _ _ _ _ e 2).mp
      (by exact ⟨by decide,by decide⟩))
  · apply ((arithmetic_transfer three directions3 (show 0 < 3 by decide)).2.2 _).mpr
    apply ((all_count 3).2.2 _).mpr
    exact (down_iff ..).mpr ⟨(2,1),Or.inr ⟨by decide,by decide,by decide,by decide⟩,rfl⟩

end Splitting.Actions.Witness
