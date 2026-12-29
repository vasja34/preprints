module

public import FlagResolution.FiniteCuts

/-! # Affinity of all conditional observations in one chamber -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set

variable {S : Finset ℝ} {x y p : Vec S}

theorem table_continuous (i : Query) : Continuous (fun x : Vec S => clipped (fraction x) i) := by
  cases i <;> simp only [clipped,fraction] <;> fun_prop

theorem pair_level (x : Vec S) (a b : ℝ) :
    fraction x a+fraction x b-1 = level (symbol S a,symbol S b,.whole) x/2 := by
  simp only [fraction,level,Letter.atV]
  ring

theorem triple_level (x : Vec S) (a b c : ℝ) :
    fraction x a+fraction x b+fraction x c-2 = level (symbol S a,symbol S b,symbol S c) x/2 := by
  unfold fraction level
  ring

theorem works (i : Query) (l : x ∈ chamber p) (t : y ∈ chamber p)
    {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (e : u+v=1) :
    clipped (fraction (u • x + v • y)) i =
      u * clipped (fraction x) i + v * clipped (fraction y) i := by
  cases i with
  | A | B | C => simp only [clipped,fraction,segment _ _ _ e]; ring
  | AB | CA | CB =>
    simp only [clipped,pair_level]
    exact flat_branch _ l t a b e
  | T =>
    simp only [clipped,triple_level]
    exact flat_branch _ l t a b e

theorem same_cuts {v w : ℝ → ℝ} (i : Query) (e : i.onSet (cuts S))
    (a : ∀ x ∈ cuts S, v x = w x) : clipped v i = clipped w i := by
  cases i with
  | A | B | C => exact a _ e
  | AB | CA | CB => simp only [clipped,a _ e.1,a _ e.2]
  | T => simp only [clipped,a _ e.1,a _ e.2.1,a _ e.2.2]

end FlagResolution.Cells
