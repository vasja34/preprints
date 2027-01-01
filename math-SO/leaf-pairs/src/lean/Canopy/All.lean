import Canopy
import Mathlib.Basic.Real.Basic

namespace Canopy
open Finset
open Classical in
noncomputable def hit (p : Prop) : ℝ := if p then 1 else 0
abbrev Prices := ℕ → ℕ → ℝ
noncomputable def cost (s : Names) (p g : Prices) :=
  ∑ x ∈ s, ∑ z ∈ s, p x z * g x z
noncomputable def rectangle (i j : ℕ) (y : Names) : Prices :=
  fun x z => hit (Edge i j y x z)
noncomputable def hamming (r t : Reading) : Prices := fun x z => hit (r x z ≠ t x z)
noncomputable def absolute (r t : Reading) : Prices :=
  fun x z => ((r x z - t x z + (t x z - r x z) : ℕ) : ℝ)

variable {f : Profile} {s y : Names} {p : Prices} {n i j : ℕ} {r t : Reading}

theorem cost_mono (pos : ∀ x z, 0 ≤ p x z) {a b : Prices}
    (le : ∀ x ∈ s, ∀ z ∈ s, a x z ≤ b x z) : cost s p a ≤ cost s p b :=
  sum_le_sum fun x hx => sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (le x hx z hz) (pos x z)

theorem lower (pos : ∀ x z, 0 ≤ p x z) (hr : Tree f r n s)
    (ht : Tree f t n s) (diff : Diff s r t) :
    ∃ i j y, Rect f s i j y ∧ cost s p (rectangle i j y) ≤ cost s p (hamming r t) ∧
      cost s p (hamming r t) ≤ cost s p (absolute r t) := by
  obtain ⟨i,j,y,h,sub⟩ := containment hr ht diff
  refine ⟨i,j,y,h,cost_mono pos ?_,cost_mono pos ?_⟩
  · intro x _ z _
    unfold rectangle hamming hit
    split
    · next e => simp [sub _ _ e]
    · split <;> norm_num
  · intro x _ z _
    unfold hamming hit absolute
    split
    · exact_mod_cast (show 1 ≤ r x z - t x z + (t x z - r x z) by omega)
    · exact Nat.cast_nonneg _

theorem exact_prices (full : mass f s = 2^n) (h : Rect f s i j y) (p : Prices) :
    ∃ r t, Tree f r n s ∧ Tree f t n s ∧ Diff s r t ∧
    cost s p (hamming r t) = cost s p (rectangle i j y) ∧
    cost s p (absolute r t) = cost s p (rectangle i j y) := by
  obtain ⟨r,t,hr,ht,ex⟩ := attain full h
  refine ⟨r,t,hr,ht,h.diff ex,?_,?_⟩
  all_goals
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro z hz
    obtain ⟨a,b⟩ := ex x hx z hz
    by_cases e : Edge i j y x z
    · rcases a e with w|w <;> simp [hamming,absolute,rectangle,hit,e,w]
    · simp [hamming,absolute,rectangle,hit,e,b e]

/-- Feasible budgets give the minimum also when the set of competitors is empty. -/
theorem minima (full : mass f s = 2^n) (pos : ∀ x z, 0 ≤ p x z) (bound : ℝ) :
    let feasible := fun g : Reading → Reading → Prices =>
      ∃ r t, Tree f r n s ∧ Tree f t n s ∧ Diff s r t ∧ cost s p (g r t) ≤ bound
    let small := ∃ i j y, Rect f s i j y ∧ cost s p (rectangle i j y) ≤ bound
    (feasible hamming ↔ small) ∧ (feasible absolute ↔ small) := by
  dsimp only
  constructor <;> constructor
  · rintro ⟨r,t,hr,ht,d,b⟩
    obtain ⟨i,j,y,h,le,_⟩ := lower pos hr ht d
    exact ⟨i,j,y,h,le.trans b⟩
  · rintro ⟨i,j,y,h,b⟩
    obtain ⟨r,t,hr,ht,d,e,_⟩ := exact_prices full h p
    exact ⟨r,t,hr,ht,d,e.le.trans b⟩
  · rintro ⟨r,t,hr,ht,d,b⟩
    obtain ⟨i,j,y,h,le,l⟩ := lower pos hr ht d
    exact ⟨i,j,y,h,le.trans (l.trans b)⟩
  · rintro ⟨i,j,y,h,b⟩
    obtain ⟨r,t,hr,ht,d,_,e⟩ := exact_prices full h p
    exact ⟨r,t,hr,ht,d,e.le.trans b⟩

end Canopy

namespace Canopy
def five : Names := {0,1,2,3,4}
def depthFive : Profile := fun x => if x < 3 then 1 else 0
def link (u v x z : ℕ) : Bool := (u == x && v == z) || (u == z && v == x)
def wide (x z : ℕ) := link 0 1 x z || link 3 4 x z
def close (x z : ℕ) := link 0 1 x z || link 0 2 x z
def six : Names := {0,1,2,3,4,5}
def depthSix : Profile := fun x => if x < 2 then 1 else 0
def trio (x z : ℕ) := link 0 1 x z || link 2 3 x z || link 2 4 x z
def repaired (x z : ℕ) := link 0 2 x z || link 2 3 x z || link 2 4 x z

theorem five_mass : mass depthFive five = 8 := by decide
theorem five_fails : scan depthFive five wide = false := by decide
theorem five_works : scan depthFive five close = true := by decide
theorem six_mass : mass depthSix six = 8 := by decide
theorem six_fails : scan depthSix six trio = false := by decide
theorem six_works : scan depthSix six repaired = true := by decide
theorem comb : scan (fun i => 2-i) {0,1,2,3} (fun _ _ => false) = true := by decide

end Canopy

#print axioms Canopy.minima
#print axioms Canopy.five_fails
#print axioms Canopy.six_works
