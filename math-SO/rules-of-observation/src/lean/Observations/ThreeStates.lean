import Observations.Windows

/-! A one-letter packet already names home, and yet one additional
place separates the two nonhome classes at the same depth. -/
namespace Observations.Examples
variable {u v : List Bool}

def threeB : Menu Bool where
  alphabetWitness := B
  packets := [[A],[B,B,B]]
  positive := by simp
  cover := by intro a; cases a <;> simp [A,B]

theorem residue_three (h : State threeB u v) : u.count B % 3 = v.count B % 3 := by
  induction h with
  | order e => rw [e.count_eq B]
  | packet e =>
    simp [threeB] at e
    rcases e with rfl|rfl <;> decide
  | back _ ih => exact ih.symm
  | chain _ _ i j => exact i.trans j
  | @extra u v w _ i =>
    rw [List.count_append,List.count_append,Nat.add_mod (u.count B),Nat.add_mod (v.count B),i]

theorem fewer (s : List Bool) : State threeB s (List.replicate (s.count B % 3) B) := by
  induction s with
  | nil => exact same_word _
  | cons a s ih =>
    cases a
    · have x : State threeB (false :: s) (B :: List.replicate (s.count B % 3) B) :=
        before_word [B] ih
      apply State.chain x
      have g : (false :: s).count B % 3 = (s.count B % 3 + 1) % 3 := by
        rw [List.count_cons]
        simp [B]
      rw [g]
      have b : s.count B % 3 = 0 ∨ s.count B % 3 = 1 ∨ s.count B % 3 = 2 := by omega
      rcases b with k|k|k <;> rw [k]
      · exact same_word _
      · exact same_word _
      exact .packet (p:=[B,B,B]) (by simp [threeB])
    have g : (true :: s).count B = s.count B := by simp [B]
    rw [g]
    exact together (.packet (p:=[A]) (by simp [threeB])) ih

theorem three_states : State threeB u v ↔ u.count B % 3 = v.count B % 3 := by
  refine ⟨residue_three,fun e => ?_⟩
  have a := fewer u
  rw [e] at a
  exact a.chain (fewer v).back

theorem no_side_reach (x : Obj Bool) : Reach threeB NoSide x ↔ Home threeB x.side := by
  constructor
  · rintro ⟨w,e,f⟩
    cases w with
    | nil => simpa using f
    | cons a s => exact False.elim (e a (by simp))
  exact fun h => ⟨[],by simp,by simpa using h⟩

theorem three_example :
    let x := atLevel 5 (by decide) [B]
    let y := atLevel 5 (by decide) [B,B]
    (¬∃ t, Separates threeB 5 NoSide 7 t x y) ∧
    Allowed NoSide 8 3 (twoCaps (α:=Bool) 5 2) ∧
    Yes threeB 5 (twoCaps 5 2) x ∧ ¬Yes threeB 5 (twoCaps 5 2) y := by
  dsimp only
  have ne : ¬State threeB [B] [B,B] := fun e => (by decide : ¬([B].count B % 3 = [B,B].count B % 3)) (residue_three e)
  refine ⟨?_,cap_budget _ (by decide),
    (cap_read (by decide) (by decide) rfl).mpr ⟨[B],by decide,same_word _⟩,?_⟩
  · rw [restricted (x:=atLevel 5 (by decide) [B]) (y:=atLevel 5 (by decide) [B,B]) (m:=5) (by decide) rfl rfl ne,no_side_reach,no_side_reach,Home,Home,three_states,three_states]
    decide
  intro h
  obtain ⟨w,b,e⟩ := (cap_read (by decide) (by decide) rfl).mp h
  have r := residue_three e
  change w.count B % 3 = 2 at r
  have := List.count_le_length (a:=B) (l:=w)
  omega

end Observations.Examples
