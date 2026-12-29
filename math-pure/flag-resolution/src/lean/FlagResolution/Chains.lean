module

public import FlagResolution.Defects
public import Mathlib.Data.Finset.Image

/-! # Propagation along an addition chain and the dimension test -/

@[expose] public section
noncomputable section
namespace FlagResolution

def grid (h : ℝ) := {a : ℝ | ∃ z : ℤ, a = (z:ℝ)*h}

theorem grid_zero (h : ℝ) : 0 ∈ grid h := ⟨0,by simp⟩
theorem grid_neg {h a : ℝ} (ha : a ∈ grid h) : -a ∈ grid h := by
  obtain ⟨j,rfl⟩ := ha
  exact ⟨-j,by simp⟩

namespace Chains

abbrev Steps := Finset (ℕ × ℕ)

/-- Dependencies may reuse an earlier sum. The bill counts each step once. -/
inductive Reach (s : Steps) : ℕ → Prop where
  | one : Reach s 1
  | add {p q : ℕ} (step : (p,q) ∈ s) (a : Reach s p) (b : Reach s q) : Reach s (p+q)

structure Plan (s : Steps) (N : ℕ) : Prop where
  goal : Reach s N
  valid : ∀ j ∈ s, 0 < j.1 ∧ 0 < j.2 ∧ j.1+j.2 ≤ N

theorem Reach.pos {s : Steps} {n : ℕ} (h : Reach s n) : 0 < n := by
  induction h with
  | one => decide
  | add _ _ _ ih jh => omega

def level (h : ℝ) (N n : ℕ) := ((N:ℝ) - n) * h

def price (R : Query → ℝ) (h : ℝ) (N : ℕ) (j : ℕ × ℕ) :=
  defect R (level h N (j.1+j.2)) (level h N j.1) (level h N j.2)

def bill (R : Query → ℝ) (h : ℝ) (N : ℕ) (s : Steps) := ∑ j ∈ s, price R h N j

def signal (R : Query → ℝ) (h : ℝ) (N : ℕ) (s : Steps) :=
  R (.C (level h N 1)) - bill R h N s - center R

variable {s : Steps} {N n : ℕ} (w : Draw) (h : ℝ)

theorem bill_nn (N : ℕ) (s : Steps) : 0 ≤ bill w.read h N s :=
  Finset.sum_nonneg fun _ _ => defect_nn w _ _ _

theorem reach_le (N : ℕ) (r : Reach s n) :
    (n:ℝ) * (w.read (.C (level h N 1)) - bill w.read h N s) + bill w.read h N s ≤
      w.read (.C (level h N n)) := by
  induction r with
  | one => simp
  | @add p q step _ _ xp xq =>
    have e : price w.read h N (p,q) ≤ bill w.read h N s :=
      Finset.single_le_sum (f := price w.read h N) (fun _ _ => defect_nn w _ _ _) step
    change defect _ (level h N (p+q)) (level h N p) (level h N q) ≤ _ at e
    rw [Nat.cast_add,add_mul]
    linarith [step_le w (level h N (p+q)) (level h N p) (level h N q)]

theorem signal_le (p : Plan s N) : ((2*N:ℕ):ℝ)*signal w.read h N s ≤ 1 := by
  have e := reach_le w h N p.goal
  rw [show level h N N = 0 by simp [level]] at e
  have u : (1:ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt p.goal.pos
  unfold signal
  push_cast
  linarith [bill_nn w h N s,center_le w,center_nn w,
    mul_le_mul_of_nonneg_right u (center_nn w)]

theorem signal_units (s : Steps) (N : ℕ) : UnitsOf w (signal w.read h N s) :=
  ((UnitsOf.read w _).sub (UnitsOf.sum (s := s) (f := price w.read h N)
    fun _ _ => defect_int w _ _ _)).sub (center_int w)

theorem pointwise (p : Plan s N) :
    ((2*N:ℕ):ℝ)*signal w.read h N s ≤ if 2*N ≤ w.dim then 1 else 0 :=
  (signal_units w h s N).detect (signal_le w h p)

theorem probability (P : Law) (p : Plan s N) :
    ((2*N:ℕ):ℝ)*signal P.mean h N s ≤ P.tail (2*N) := by
  have sum : Report P (fun w => bill w.read h N s) (bill P.mean h N s) :=
    Report.sum s (F := fun j v => price v.read h N j) (A := price P.mean h N)
      (fun _ _ => defect_mean P _ _ _)
  exact ((((Report.read P _).sub sum).sub (center_mean P)).mul ((2*N:ℕ):ℝ)).tail _
    (fun v => pointwise v h p)

end Chains
end FlagResolution
