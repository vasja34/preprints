module

public import CycleBirths.Variations

@[expose] public section
noncomputable section
namespace CycleBirths

open Finset

def life (a b : ℝ) := b - a

def overlap (a b c d : ℝ) : ℝ := max (min b d - max a c) 0

def move (a b c d : ℝ) : ℝ :=
  min (|a-c| + |b-d|) (life a b + life c d)

theorem endpoint_price (a b c d : ℝ) :
    move a b c d = life a b + life c d - 2 * overlap a b c d := by
  unfold move life overlap
  have e : |a-c| + |b-d| = (b-a)+(d-c)-2*(min b d - max a c) := by
    rcases le_total a c with hac|hac <;> rcases le_total b d with hbd|hbd
    · rw [abs_of_nonpos (by linarith : a-c ≤ 0), abs_of_nonpos (by linarith : b-d ≤ 0),
        min_eq_left hbd, max_eq_right hac]
      ring
    · rw [abs_of_nonpos (by linarith : a-c ≤ 0), abs_of_nonneg (by linarith : 0 ≤ b-d),
        min_eq_right hbd, max_eq_right hac]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-c), abs_of_nonpos (by linarith : b-d ≤ 0),
        min_eq_left hbd, max_eq_left hac]
      ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ a-c), abs_of_nonneg (by linarith : 0 ≤ b-d),
        min_eq_right hbd, max_eq_left hac]
      ring
  rw [e]
  rcases le_total 0 (min b d - max a c) with h|h
  · rw [max_eq_left h, min_eq_left (by linarith)]
  · rw [max_eq_right h, min_eq_right (by linarith)]
    ring

theorem containment (a b c d : ℝ) (live : c < d) :
    overlap a b c d = life c d ↔ a ≤ c ∧ d ≤ b := by
  unfold overlap life
  constructor
  · intro h
    have hg : 0 < max (min b d - max a c) 0 := by linarith
    have hp := (lt_max_iff.mp hg).resolve_right (lt_irrefl 0)
    rw [max_eq_left hp.le] at h
    constructor <;> linarith [min_le_left b d, min_le_right b d, le_max_left a c, le_max_right a c]
  · rintro ⟨l,r⟩
    rw [max_eq_right l, min_eq_right r, max_eq_left (by linarith)]

/-- Include unmatched mass using intervals of zero length in the opposite list. -/
theorem sum_prices {ι : Type*} (s : Finset ι) (m a b c d : ι → ℝ) :
    ∑ i ∈ s, m i * move (a i) (b i) (c i) (d i) =
      (∑ i ∈ s, m i * life (a i) (b i)) +
      (∑ i ∈ s, m i * life (c i) (d i)) -
      2 * ∑ i ∈ s, m i * overlap (a i) (b i) (c i) (d i) := by
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [endpoint_price]
  ring

theorem best_overlap {ι : Type*} (E : Set ι) (cost overlapOf : ι → ℝ) (u v : ℝ)
    (identity : ∀ p ∈ E, cost p = u + v - 2 * overlapOf p)
    (p : ι) (hp : p ∈ E) :
    (∀ q ∈ E, cost p ≤ cost q) ↔ (∀ q ∈ E, overlapOf q ≤ overlapOf p) := by
  constructor <;> intro h q hq <;> specialize h q hq <;>
    linarith [identity p hp, identity q hq]

theorem mismatch_price (u v o : ℝ) (fits : o ≤ v) :
    u - v ≤ u + v - 2*o ∧ u + v - 2*o = (u-v) + 2*(v-o) := by
  constructor <;> linarith

theorem near_identity (a b d : ℝ) (hab : a ≤ b) (had : a ≤ d) :
    move a b a d = |b-d| := by
  unfold move life
  rw [sub_self, abs_zero, zero_add, min_eq_left]
  rw [abs_le]
  constructor <;> linarith

end CycleBirths
