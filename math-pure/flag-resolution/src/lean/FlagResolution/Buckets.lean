module

public import FlagResolution.Scores
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Fin

/-! # Which one score cell can change a reading -/

@[expose] public section
noncomputable section
namespace FlagResolution.Scores

def distance (m : ℕ) (r a : ℝ) := (m:ℝ)*|a|/r
def cell (m : ℕ) (r a : ℝ) := ⌊distance m r a⌋₊

variable {r a : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m)

theorem distance_bounds (hr : 0 < r) (hm : 0 < m) (ha : |a| < r) :
    distance m r a ∈ Set.Ico (0:ℝ) m := by
  unfold distance
  exact ⟨by positivity, (div_lt_iff₀ hr).mpr (mul_lt_mul_of_pos_left ha (by positivity))⟩

def bucket (hr : 0 < r) (hm : 0 < m) (ha : |a| < r) : Fin m :=
  ⟨cell m r a,(Nat.floor_lt (distance_bounds hr hm ha).1).mpr (distance_bounds hr hm ha).2⟩

/-- An inclusive negative cut and a strict positive loss use different endpoints. -/
def hit (a x t : ℝ) : ℕ :=
  if a ≤ 0 then (if t ≤ x then 1 else 0) else (if x ≤ t then 1 else 0)

def base (a : ℝ) (j : ℕ) : ℤ := if a ≤ 0 then j else -(j:ℤ)-1

def chance (a x : ℝ) := if a ≤ 0 then x else 1-x

def part (m : ℕ) (r a : ℝ) := distance m r a - (cell m r a:ℝ)

theorem chance_bounds (hr : 0 < r) (hm : 0 < m) (ha : |a| < r) :
    chance a (part m r a) ∈ Set.Icc (0:ℝ) 1 := by
  have l := Nat.floor_le (distance_bounds hr hm ha).1
  have h := Nat.lt_floor_add_one (distance m r a)
  simp only [chance,part,cell,Set.mem_Icc]
  split <;> constructor <;> linarith

theorem hit_le (a x t : ℝ) : hit a x t ≤ 1 := by
  unfold hit
  split_ifs <;> decide

theorem base_balance (m : ℕ) (r a : ℝ) :
    (base a (cell m r a):ℝ) + chance a (part m r a) = -(m:ℝ)*a/r := by
  unfold base chance part distance
  split
  · rename_i h
    rw [abs_of_nonpos h]
    push_cast
    ring
  · rename_i h
    rw [abs_of_pos (lt_of_not_ge h)]
    push_cast
    ring

def credit (s a : ℝ) : ℤ := 1 - ((below s a + below (-s) a : ℕ):ℤ)

theorem credit_total (v : Fin m → ℝ) (a : ℝ) :
    ∑ j, credit (v j) a = (m : ℤ) - (paired v).lost a := by
  simp only [credit,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,paired,Nat.cast_sum]

variable {u : Fin m → ℝ} (hu : valid u)

include hr hu in
theorem credit_test (j : Fin m) (a : ℝ) :
    credit (score r u j) a =
      if a ≤ 0 then (if (j.val:ℝ) + u j ≤ distance m r a then 1 else 0)
      else (if (j.val:ℝ) + u j < distance m r a then -1 else 0) := by
  obtain ⟨p,_⟩ := score_bounds hr hu j
  have e : (j.val:ℝ) + u j < distance m r a ↔ score r u j < |a| := by
    rw [distance,lt_div_iff₀ hr,score,div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt j.isLt :
      (0:ℝ) < m),mul_comm r,mul_comm |a|]
  have f : (j.val:ℝ) + u j ≤ distance m r a ↔ score r u j ≤ |a| := by
    rw [distance,le_div_iff₀ hr,score,div_le_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt j.isLt :
      (0:ℝ) < m),mul_comm r,mul_comm |a|]
  unfold credit below
  simp only [e,f]
  by_cases h : a ≤ 0
  · rw [abs_of_nonpos h]
    split_ifs <;> first | norm_num1; done | linarith
  · rw [abs_of_pos (lt_of_not_ge h)]
    split_ifs <;> first | norm_num1; done | linarith

end FlagResolution.Scores
