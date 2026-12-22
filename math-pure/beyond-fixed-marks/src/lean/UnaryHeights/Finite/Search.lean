module

public import Mathlib

@[expose] public section

/-! One transcript uses rational comparisons against one unknown real.
The midpoint goes to the upper bank on a tie. -/

namespace HeightTest.Search

structure Trace where
  lo : ℚ
  hi : ℚ
  log : List (ℚ × Bool)

/-- Each level evaluates one answer and records it in the transcript. -/
def bisect (ask : ℚ → Bool) : ℕ → ℚ → ℚ → Trace
  | 0, l, h => ⟨l, h, []⟩
  | b+1, l, h =>
    let q := (l + h) / 2
    let a := ask q
    let v := if a then bisect ask b q h else bisect ask b l q
    ⟨v.lo, v.hi, (q,a) :: v.log⟩

variable {ask : ℚ → Bool} {x : ℝ}

theorem length (ask : ℚ → Bool) (b : ℕ) (l h : ℚ) :
    (bisect ask b l h).log.length = b := by
  induction b generalizing l h with
  | zero => rfl
  | succ b ih =>
    rw [bisect]
    dsimp only
    split <;> simp only [List.length_cons, ih]

theorem faithful (ask : ℚ → Bool) (b : ℕ) (l h : ℚ) :
    ∀ v ∈ (bisect ask b l h).log, ask v.1 = v.2 := by
  induction b generalizing l h with
  | zero => simp [bisect]
  | succ b ih =>
    intro v m
    rw [bisect, List.mem_cons] at m
    rcases m with rfl|m
    · rfl
    · split at m <;> exact ih _ _ _ m

theorem lower (ask : ℚ → Bool) (b : ℕ) (l h : ℚ) :
    (bisect ask b l h).lo = l ∨
      ((bisect ask b l h).lo,true) ∈ (bisect ask b l h).log := by
  induction b generalizing l h with
  | zero => exact Or.inl rfl
  | succ b ih =>
    rw [bisect]
    dsimp only
    split
    next z =>
      right
      rcases ih ((l+h)/2) h with e|m
      · exact List.mem_cons.mpr (Or.inl (Prod.ext e z.symm))
      · exact List.mem_cons_of_mem _ m
    next =>
      rcases ih l ((l+h)/2) with e|m
      · exact Or.inl e
      · exact Or.inr (List.mem_cons_of_mem _ m)

theorem bracket (oracle : ∀ q, ask q = true ↔ (q : ℝ) < x)
    (b : ℕ) (l h : ℚ) (a : (l : ℝ) ≤ x) (c : x ≤ (h : ℝ)) :
    ((bisect ask b l h).lo : ℝ) ≤ x ∧ x ≤ ((bisect ask b l h).hi : ℝ) ∧
    ((bisect ask b l h).hi : ℝ) - ((bisect ask b l h).lo : ℝ) =
      ((h : ℝ) - l) / 2^b := by
  induction b generalizing l h with
  | zero => simpa [bisect] using And.intro a c
  | succ b ih =>
    rw [bisect]
    dsimp only
    split
    next z =>
      obtain ⟨u,v,e⟩ := ih _ h ((oracle _).mp z).le c
      refine ⟨u,v,?_⟩
      rw [e, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      ring
    next z =>
      obtain ⟨u,v,e⟩ := ih l _ a (not_lt.mp (mt (oracle _).mpr z))
      refine ⟨u,v,?_⟩
      rw [e, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
      ring

/-- The target needs only a lower bound at the final recorded yes.
If the lower endpoint never moves, the initial promise supplies it. -/
theorem estimate {y : ℝ} (oracle : ∀ q, ask q = true ↔ (q : ℝ) < x)
    (b : ℕ) (l h : ℚ) (a : (l : ℝ) ≤ x) (c : x ≤ (h : ℝ)) (g : (l : ℝ) ≤ y)
    (pass : (bisect ask b l h).lo ≠ l → ((bisect ask b l h).lo : ℝ) < y) :
    x - y ≤ ((h : ℝ) - l) / 2^b := by
  obtain ⟨_,v,e⟩ := bracket oracle b l h a c
  rw [← e]
  by_cases z : (bisect ask b l h).lo = l
  · rw [z]
    exact sub_le_sub v g
  · exact sub_le_sub v (pass z).le

end HeightTest.Search
