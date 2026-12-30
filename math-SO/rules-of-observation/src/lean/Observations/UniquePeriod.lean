import Observations.Displays

/-! The displayed modulus is recoverable from the tie relation alone.
Stability is essential in the orientation corollary. -/
namespace Observations.Signed

variable {β : Type} {f : Term → β} {m n : Nat}

def WithPeriod (f : Term → β) (n : Nat) :=
  0 < n ∧ ∀ x y, f x = f y ↔ residue n x = residue n y

theorem period_bound (p : WithPeriod f m) (q : WithPeriod f n) : m ≤ n := by
  apply Nat.le_of_not_gt
  intro h
  let x := showForm (readInt n)
  let z := showForm (readInt 0)
  have e : f x = f z := by
    rw [q.2]
    simp only [x,z,residue,weight_onto,Int.emod_self,Int.zero_emod]
  have s := (p.2 _ _).mp e
  have i := (period_exact m p.1).1
  have d : residue m x = n := i _ (by omega) (by omega)
  have r : residue m z = 0 := i _ (Int.le_refl _) (by omega)
  have := q.1
  omega

theorem unique_period (p : WithPeriod f m) (q : WithPeriod f n) : m = n :=
  Nat.le_antisymm (period_bound p q) (period_bound q p)

theorem modulus (h : Sound f) (s : Stable f) (p : ∃ x y, f x = f y ∧ ¬x ≃ₛ y) :
    ∃ n, WithPeriod f n ∧ ∀ j, WithPeriod f j → j = n := by
  rcases classify h s with a|⟨n,b,d⟩
  · obtain ⟨x,y,v,w⟩ := p
    exact False.elim (w ((a _ _).mp v))
  exact ⟨n,⟨b,d⟩,fun _ e => unique_period e ⟨b,d⟩⟩

def twoLight (x : Term) := decide (weight x = 2)

theorem stability_needed :
    Sound twoLight ∧ twoLight .a = twoLight .b ∧ ¬Stable twoLight ∧
    twoLight (act .a (.a ◇ .a)) ≠ twoLight (act .b (.a ◇ .a)) ∧
    twoLight (mirror (act .a (.a ◇ .a))) ≠ twoLight (act (mirror .a) (mirror (.a ◇ .a))) := by
  refine ⟨?_,by decide,?_,by decide,by decide⟩
  · intro x y e
    simp only [twoLight,(weight_iff x y).mp e]
  intro h
  have := h .a .b (by decide) .a
  exact (by decide : twoLight (.a ◇ .a) ≠ twoLight (.b ◇ .a)) this

end Observations.Signed
