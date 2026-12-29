module

public import FlagResolution.Buckets

/-! # Counting a reflected pair of scores in the boundary cell -/

@[expose] public section
noncomputable section
namespace FlagResolution.Scores
open Finset

def sign (a : ℝ) : ℤ := if a ≤ 0 then 1 else -1

variable {r a : ℝ} {m : ℕ} {u : Fin m → ℝ}
  (hr : 0 < r) (hm : 0 < m) (ha : |a| < r) (hu : valid u)
include hr hm ha hu

theorem split_credit (j : Fin m) :
    credit (score r u j) a = (if j < bucket hr hm ha then sign a else 0) +
      if j = bucket hr hm ha then
        base a 0 + (hit a (part m r a) (u j):ℤ) else 0 := by
  rw [credit_test hr hu]
  have l : (cell m r a:ℝ) ≤ distance m r a := Nat.floor_le (distance_bounds hr hm ha).1
  have v : distance m r a < (cell m r a:ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨x,y⟩ := hu j
  rcases lt_trichotomy j (bucket hr hm ha) with h | h | h
  · have jh : (j.val:ℝ)+1 ≤ cell m r a := by exact_mod_cast h
    have b : (j.val:ℝ) + u j < distance m r a := by linarith
    simp [h,h.ne,b,b.le,sign]
  · rw [ite_eq_right (not_lt.mpr h.ge),ite_eq_left h]
    have e : j.val = cell m r a := congrArg Fin.val h
    rw [e]
    unfold base hit part
    split_ifs <;> first | norm_num1; done | linarith
  · have jh : (cell m r a:ℝ)+1 ≤ j.val := by exact_mod_cast h
    have b : distance m r a < (j.val:ℝ) + u j := by linarith
    simp [not_lt.mpr h.le,h.ne',not_lt.mpr b.le,not_le.mpr b]

theorem one_cell :
    (m:ℤ) - (train r u).lost a = base a (cell m r a) +
      (hit a (part m r a) (u (bucket hr hm ha)):ℤ) := by
  rw [train,← credit_total]
  simp_rw [split_credit hr hm ha hu]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_ite_eq' _ (bucket hr hm ha),
    ite_eq_left (mem_univ _)]
  have e : univ.filter (fun j => j < bucket hr hm ha) = Iio (bucket hr hm ha) := by
    ext
    simp
  rw [e,Fin.card_Iio,nsmul_eq_mul]
  change (cell m r a:ℤ) * sign a + _ = _
  unfold sign base
  split <;> ring

theorem frac_units :
    2*(m:ℝ) * (train r u).frac a =
      (m:ℝ) + ((base a (cell m r a):ℤ):ℝ) + (hit a (part m r a) (u (bucket hr hm ha)):ℝ) := by
  have e := congrArg (fun n : ℤ => (n:ℝ)) (one_cell hr hm ha hu)
  push_cast at e
  unfold Spectrum.frac
  push_cast
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith

end FlagResolution.Scores
