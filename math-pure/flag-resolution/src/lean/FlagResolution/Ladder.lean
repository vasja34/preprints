module

public import FlagResolution.Defects
public import FlagResolution.GridLaw

/-! # Passing one rank unit through consecutive levels -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Finset

/-- n bounded intervals and one terminal cell. Only the first n+1 entries matter. -/
structure Mesh (v : ℕ → ℝ) (n : ℕ) : Prop where
  start : v 0 = 0
  inc : ∀ i < n, v i < v (i+1)

namespace Mesh
variable {n : ℕ} {v : ℕ → ℝ}
theorem strict (g : Mesh v n) {i j : ℕ} (h : i < j) (e : j ≤ n) : v i < v j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases t : i = j
    · subst i
      exact g.inc j e
    exact (ih (by omega) (by omega)).trans (g.inc j e)

theorem mono (g : Mesh v n) {i j : ℕ} (h : i ≤ j) (e : j ≤ n) : v i ≤ v j := by
  rcases h.eq_or_lt with t | t
  · rw [t]
  exact (g.strict t e).le

theorem nn (g : Mesh v n) {i : ℕ} (hi : i ≤ n) : 0 ≤ v i := by
  simpa [g.start] using g.mono (Nat.zero_le i) hi
end Mesh

def cost (q : ℝ → ℝ) (a b : ℝ) := q a - 2*q b + q (2*b-a)
def bill (q : ℝ → ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ range n, cost q (v i) (v (i+1))) + q (v n)

namespace Ladder

def panel (x : ℝ) : Set Query :=
  {.C x,.A (-x),.B (-x),.CA x (-x),.CB x (-x)}
def corner (a b : ℝ) := Query.T a (-b) (-b)
def tests (v : ℕ → ℝ) (n : ℕ) :=
  insert (Query.AB 0 0) ((⋃ i ∈ range (n+1), panel (v i)) ∪
    {e | ∃ i < n, e = corner (v i) (v (i+1))})

def slack (R : Query → ℝ) (x : ℝ) :=
  R (.CA x (-x)) + R (.CB x (-x)) + (1-R (.A (-x))) + (1-R (.B (-x))) - 2*R (.C x)

def step (R : Query → ℝ) (x y : ℝ) := R (corner x y) + slack R y
def check (R : Query → ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  R (.AB 0 0) + slack R (v 0) + (∑ i ∈ range n, step R (v i) (v (i+1))) + R (.C (v n))

variable (w : Draw)
theorem slack_nn (x : ℝ) : 0 ≤ slack w.read x := by
  unfold slack
  linarith [w.ca x (-x),w.cb x (-x)]

theorem descend (x y : ℝ) :
    min (1/(w.dim:ℝ)) (w.read (.C x)) ≤ step w.read x y +
      min (1/(w.dim:ℝ)) (w.read (.C y)) := by
  rcases lt_or_ge 0 (w.read (.C y)) with h | h
  · rw [min_eq_left ((UnitsOf.read w _).positive h)]
    exact le_trans (min_le_left _ _) (le_add_of_nonneg_left
      (add_nonneg (w.bounded _).1 (slack_nn w _)))
  · rw [min_eq_right (h.trans (by positivity))]
    apply le_trans (min_le_right _ _)
    unfold step slack corner
    linarith [w.tri x (-y) (-y),(w.bounded (.CA y (-y))).1,(w.bounded (.CB y (-y))).1]

theorem start :
    1/(w.dim:ℝ) ≤ w.read (.AB 0 0) + slack w.read 0 + min (1/(w.dim:ℝ)) (w.read (.C 0)) := by
  by_cases h : 0 < w.read (.C 0)
  · rw [min_eq_left ((UnitsOf.read w _).positive h)]
    exact le_add_of_nonneg_left (add_nonneg (w.bounded _).1 (slack_nn w _))
  · have v : 1/(w.dim:ℝ) ≤ 1 := (div_le_one w.dim_pos).mpr
      (by exact_mod_cast Nat.succ_le_of_lt w.pos)
    simp only [slack,neg_zero,min_def]
    split <;> linarith [w.ab 0 0,(w.bounded (.CA 0 0)).1,(w.bounded (.CB 0 0)).1]

theorem check_one (v : ℕ → ℝ) (n : ℕ) (hv : v 0 = 0) : 1/(w.dim:ℝ) ≤ check w.read v n := by
  let f := fun i => min (1/(w.dim:ℝ)) (w.read (.C (v i)))
  have u : ∑ i ∈ range n, (f i - f (i+1)) ≤ ∑ i ∈ range n, step w.read (v i) (v (i+1)) :=
    sum_le_sum fun i _ => sub_le_iff_le_add.mpr (descend w _ _)
  rw [sum_range_sub'] at u
  unfold f at u
  rw [hv] at u
  rw [check,hv]
  linarith [start w,min_le_right (1/(w.dim:ℝ)) (w.read (.C (v n)))]

theorem slack_mean (P : Law) (x : ℝ) :
    Report P (fun u => slack u.read x) (slack P.mean x) := by
  open Report in
    exact ((((read P _).add (read P _)).add ((const P _).sub (read P _))).add
      ((const P _).sub (read P _))).sub ((read P _).mul _)

theorem master (P : Law) (v : ℕ → ℝ) (n : ℕ) (hv : v 0 = 0) : P.invDim ≤ check P.mean v n := by
  have e := Report.sum (range n) (F := fun i u => step u.read (v i) (v (i+1)))
    (A := fun i => step P.mean (v i) (v (i+1)))
    (P := P) (fun i _ => (Report.read P _).add (slack_mean P _))
  have a : Report P (fun u => check u.read v n) (check P.mean v n) :=
    (((Report.read P _).add (slack_mean P _)).add e).add (Report.read P _)
  exact (inverse_mean P).mono a fun u => check_one u _ _ hv

end Ladder
end FlagResolution
