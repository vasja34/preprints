import Splitting.Construction
import Splitting.Samples
import Splitting.Line
import Splitting.Identification
import Splitting.Changes

namespace Splitting
open Term Form Run

theorem first_trade : a ◇ (a ◇ b) ≃ₛ a :=
  (Eqv.pair (.refl a) Eqv.splitC.symm).trans Eqv.splitA.symm

theorem spare_row :
    normal (b ◇ c ◇ a ◇ b ◇ a) = mid ∧
    feed (b ◇ c ◇ a ◇ b ◇ a) (pos (more tip)) = pos (more tip) :=
  ⟨rfl,rfl⟩

def short := b ◇ a ◇ a
def changed := b ◇ a ◇ b
def twin := b ◇ b

theorem copy_test :
    normal short = pos tip ∧ normal changed = neg tip ∧
    normal (act short twin) = neg (more tip) ∧
    normal (act changed twin) = pos (more tip) ∧
    (∀ x, act short x ≃ₛ x) ∧ (∀ x, act changed x ≃ₛ mirror x) :=
  ⟨rfl,rfl,rfl,rfl,change_code ((normal_iff short a).mpr rfl),
    change_code ((normal_iff changed b).mpr rfl)⟩

theorem receipt :
    build b short twin = pos (more tip) ∧ build a short twin = neg (more tip) ∧
    lamp (law b short twin ◇ twin) = true ∧ lamp (law a short twin ◇ twin) = false ∧
    normal (act a a) = pos tip ∧ build c a a = mid ∧ lamp (law c a a ◇ a) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem two_readers :
    lamp a = (!toggle a) ∧ lamp b = (!toggle b) ∧ lamp c = (!toggle c) ∧
    lamp two ≠ (!toggle two) := by decide

theorem two_off :
    screen c two a = false ∧ screen c two b = false ∧ screen c two (two ◇ a) = false ∧
    screen c two two = false ∧ screen c two c = true ∧ screen c two (two ◇ two) = true := by
  decide

theorem distant :
    screen two five (two ◇ two) = false ∧ screen two five two = true ∧
    screen twin a c = false ∧ screen twin a twin = true := by decide

theorem predictions :
    row lamp b c two = false ∧ row lamp b c c = true ∧ row lamp b a a = true ∧
    (∀ q : Term → Bool, Respects q → row q a c two = false → row q a a a ≠ true) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro q hq off lit
  have eq : row q a c two = row q a a a := hq _ _ (neutral two)
  exact Bool.noConfusion (off.symm.trans (eq.trans lit))

theorem unknown_at_one :
    (∀ x, row (atValue 1) a c x = row (atValue (-1)) b c x) ∧
    atValue 1 ≠ atValue (-1) ∧ ¬ Blind (atValue 1) ∧ ¬ Blind (atValue (-1)) := by
  refine ⟨?_,fun h => Bool.noConfusion (congrFun h a),seen_elsewhere _,seen_elsewhere _⟩
  intro x
  rw [row_a,row_b,Bool.eq_iff_iff]
  simp [atValue,weight,reflected]

theorem short_sample :
    (∀ x, (x = a ∨ x = b ∨ x = c) → ∀ v, (v = c ∨ v = a) →
      row (atValue 3) a v x = false ∧ row (atValue 3) b v x = false) ∧
    row (atValue 3) a a two = true ∧ row (atValue 3) b a two = false := by
  refine ⟨?_,rfl,rfl⟩
  rintro _ (rfl|rfl|rfl) _ (rfl|rfl) <;> exact ⟨rfl,rfl⟩

theorem reversed_sample :
    screen (a ◇ a ◇ a) b (a ◇ two) = true ∧ screen (a ◇ a ◇ a) b (b ◇ two) = false ∧
    normal (act (b ◇ b ◇ b) two) = normal (b ◇ b ◇ b ◇ b ◇ b ◇ b) :=
  ⟨rfl,rfl,rfl⟩

end Splitting
