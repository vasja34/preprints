module

public import FlagResolution.Paths

/-! # Positioning ladder scores strictly between adjacent levels -/

@[expose] public section
noncomputable section
namespace FlagResolution.Build
open Finset Scores

variable {v : ℕ → ℝ} {n : ℕ}

def marker (v : ℕ → ℝ) (n i : ℕ) :=
  if i < n then (v i + v (i+1))/2 else v i + 1

theorem after (g : Mesh v n) (i : ℕ) : v i < marker v n i := by
  unfold marker
  split
  · rename_i h
    linarith [g.inc _ h]
  · linarith

theorem before (g : Mesh v n) {i j : ℕ} (h : i < j) (hj : j ≤ n) :
    marker v n i < v j := by
  have b := h.trans_le hj
  rw [marker,ite_eq_left b]
  linarith [g.inc _ b,g.mono h hj]

namespace Path

variable (z : Path n)

def active (j : Fin (z.k 0)) := (range (n+1)).filter (fun i => j.val < z.k i)
theorem live (j : Fin (z.k 0)) : (z.active j).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),j.isLt⟩⟩

def marks (v : ℕ → ℝ) (j : Fin (z.k 0)) := (z.active j).sup' (z.live j) (marker v n)

theorem above (g : Mesh v n) (i : ℕ) (hi : i ≤ n) (j : Fin (z.k 0)) (h : j.val < z.k i) :
    v i < z.marks v j := (after g _).trans_le (le_sup' (marker v n)
      (show i ∈ z.active j from mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),h⟩))

theorem beneath (g : Mesh v n) (i : ℕ) (hi : i ≤ n) (j : Fin (z.k 0)) (h : z.k i ≤ j.val) :
    z.marks v j < v i := by
  apply (sup'_lt_iff _).mpr
  intro a ha
  have r := (mem_filter.mp ha).2
  apply before g _ hi
  by_contra! e
  exact (not_lt.mpr ((z.anti e).trans h)) r

theorem positive_mark (g : Mesh v n) (j : Fin (z.k 0)) : 0 < z.marks v j :=
  g.start ▸ z.above g 0 (Nat.zero_le _) j j.isLt

theorem count (m a : ℕ) (e : a ≤ m) :
    (∑ j : Fin m, if j.val < a then (1:ℤ) else 0) = a := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < a then (1:ℤ) else 0),← sum_filter]
  have t : (range m).filter (fun i => i < a) = range a := by
    ext i
    simp
    omega
  simp [t]

theorem fraction_iff (v : ℕ → ℝ) (a b : ℝ) :
    (paired (z.marks v)).frac a = b ↔
      (z.k 0:ℝ) + ((∑ j, credit (z.marks v j) a:ℤ):ℝ) = z.dim*b := by
  have p : (0:ℝ) < z.dim := by exact_mod_cast z.positive
  rw [credit_total,Spectrum.frac]
  push_cast
  rw [dim] at p ⊢
  push_cast at p ⊢
  have zpos : (0:ℝ) < z.k 0 := by exact_mod_cast z.pos
  field_simp
  constructor <;> intro e <;> linarith

theorem fractions (g : Mesh v n) (i : ℕ) (hi : i ≤ n) :
    (paired (z.marks v)).frac (v i) = (z.k i:ℝ)/z.dim ∧
    (paired (z.marks v)).frac (-v i) = 1 - (z.k i:ℝ)/z.dim := by
  have eq (j : Fin (z.k 0)) :
      credit (z.marks v j) (v i) = (if j.val < z.k i then 1 else 0) - 1 ∧
      credit (z.marks v j) (-v i) = -((if j.val < z.k i then 1 else 0) - 1) := by
    have t := z.positive_mark g j
    have l := g.nn hi
    unfold credit below
    by_cases h : j.val < z.k i
    · have b := z.above g _ hi j h
      split_ifs <;> first | norm_num; done | linarith
    · have b := z.beneath g _ hi j (le_of_not_gt h)
      split_ifs <;> first | norm_num; done | linarith
  have p : (0:ℝ) < z.dim := by exact_mod_cast z.positive
  rw [fraction_iff,fraction_iff]
  simp_rw [fun j => (eq j).1,fun j => (eq j).2,sum_neg_distrib,sum_sub_distrib,
    count _ _ (z.anti (Nat.zero_le i)),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
  unfold dim
  push_cast
  constructor <;> ring

end Path
end FlagResolution.Build
