module

public import CopulaIntervals.Square

@[expose] public section
namespace OrderSeven
open Prefix

theorem cells_suffice {g : Grid ℝ}
    (unit : ∀ i j : ℕ, i < 7 → j < 7 →
      g i (j+1) + g (i+1) j ≤ g i j + g (i+1) (j+1)) :
    ∀ i j k l, i ≤ j → j ≤ 7 → k ≤ l → l ≤ 7 → g i l + g j k ≤ g i k + g j l := by
  intro i j k l hij hj hkl hl
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (add_comm _ _)
  | succ b hb ih =>
    have strip : g b l + g (b+1) k ≤ g b k + g (b+1) l := by
      clear ih
      induction l, hkl using Nat.le_induction with
      | base => exact le_rfl
      | succ a ha step =>
        have u := unit b a (by omega) (by omega)
        have v := step (by omega)
        linarith
    linarith [ih (by omega)]

set_option maxHeartbeats 1500000 in
theorem face_copula {u v : ℝ} (h : 0 ≤ u) (k : u ≤ 1/2) (l : 0 ≤ v) (m : v ≤ 1/2) :
    RealCopula 7 (face u v) := by
  constructor
  · intro i hi
    simpa [face] using half_is_copula.1 i hi
  apply cells_suffice
  intro i j hi hj
  interval_cases i <;> interval_cases j
  · change ((0 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((0 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((1 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((1 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((1 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((1 : ℤ) : ℝ)/2 + ((3 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((3 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + (2-u)
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + (2-u) ≤ ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((1 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((1 : ℤ) : ℝ)/2 ≤ ((1 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + ((3 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((3 : ℤ) : ℝ)/2 + ((3 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change (2-u) + ((4 : ℤ) : ℝ)/2 ≤ ((3 : ℤ) : ℝ)/2 + ((5 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((4 : ℤ) : ℝ)/2 + ((5 : ℤ) : ℝ)/2 ≤ (2-u) + ((6 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((4 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2 ≤ ((4 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((1 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((1 : ℤ) : ℝ)/2 + ((3 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((3 : ℤ) : ℝ)/2 + ((3 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((4 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2 ≤ ((3 : ℤ) : ℝ)/2 + ((5 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((5 : ℤ) : ℝ)/2 + ((5 : ℤ) : ℝ)/2 ≤ ((4 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((6 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2 ≤ ((5 : ℤ) : ℝ)/2 + ((7 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((6 : ℤ) : ℝ)/2 + ((7 : ℤ) : ℝ)/2 ≤ ((6 : ℤ) : ℝ)/2 + ((8 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((3 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + (2-v)
    push_cast
    linarith
  · change ((4 : ℤ) : ℝ)/2 + (2-v) ≤ ((3 : ℤ) : ℝ)/2 + ((5 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((5 : ℤ) : ℝ)/2 + ((5 : ℤ) : ℝ)/2 ≤ ((4 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((6 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2 ≤ ((5 : ℤ) : ℝ)/2 + ((8 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((7 : ℤ) : ℝ)/2 + ((8 : ℤ) : ℝ)/2 ≤ ((6 : ℤ) : ℝ)/2 + ((9 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((8 : ℤ) : ℝ)/2 + ((9 : ℤ) : ℝ)/2 ≤ ((7 : ℤ) : ℝ)/2 + ((10 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change (2-v) + ((2 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((5 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2 ≤ (2-v) + ((6 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((6 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2 ≤ ((5 : ℤ) : ℝ)/2 + ((7 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((8 : ℤ) : ℝ)/2 + ((7 : ℤ) : ℝ)/2 ≤ ((6 : ℤ) : ℝ)/2 + ((9 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((9 : ℤ) : ℝ)/2 + ((9 : ℤ) : ℝ)/2 ≤ ((8 : ℤ) : ℝ)/2 + ((10 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((10 : ℤ) : ℝ)/2 + ((10 : ℤ) : ℝ)/2 ≤ ((9 : ℤ) : ℝ)/2 + ((12 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((2 : ℤ) : ℝ)/2 + ((0 : ℤ) : ℝ)/2 ≤ ((0 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((4 : ℤ) : ℝ)/2 + ((2 : ℤ) : ℝ)/2 ≤ ((2 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((6 : ℤ) : ℝ)/2 + ((4 : ℤ) : ℝ)/2 ≤ ((4 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((7 : ℤ) : ℝ)/2 + ((6 : ℤ) : ℝ)/2 ≤ ((6 : ℤ) : ℝ)/2 + ((8 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((9 : ℤ) : ℝ)/2 + ((8 : ℤ) : ℝ)/2 ≤ ((7 : ℤ) : ℝ)/2 + ((10 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((10 : ℤ) : ℝ)/2 + ((10 : ℤ) : ℝ)/2 ≤ ((9 : ℤ) : ℝ)/2 + ((12 : ℤ) : ℝ)/2
    push_cast
    linarith
  · change ((12 : ℤ) : ℝ)/2 + ((12 : ℤ) : ℝ)/2 ≤ ((10 : ℤ) : ℝ)/2 + ((14 : ℤ) : ℝ)/2
    push_cast
    linarith

theorem face_pins (u v : ℝ) : Pins (face u v) := by
  obtain ⟨r11,r14,r22,r23,r32,r34,r41,r43,r36,r45,r54,r55,r63,r66⟩ := inside_pinned half_inside
  unfold Pins
  refine ⟨r11, r14, r22, r23, r32, r34, r41, r43, r36, r45, r54, r55, r63, r66⟩

theorem square_exact (f : Grid ℝ) :
    RealCopula 7 f ∧ Pins f ↔ InSquare f := by
  refine ⟨fun h => square_necessary f h.1 h.2, ?_⟩
  rintro ⟨u,v,h,k,l,m,r⟩
  have hf := face_copula h k l m
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [r 0 i (by decide) hi, r i 0 hi (by decide), r i 7 hi le_rfl, r 7 i le_rfl hi]
    exact hf.1 i hi
  · intro a b c d p q z w
    rw [r a d (p.trans q) w, r b c q (z.trans w), r a c (p.trans q) (z.trans w), r b d q w]
    exact hf.2 _ _ _ _ p q z w
  · unfold Pins
    rw [r 1 1 (by decide) (by decide),
        r 1 4 (by decide) (by decide),
        r 2 2 (by decide) (by decide),
        r 2 3 (by decide) (by decide),
        r 3 2 (by decide) (by decide),
        r 3 4 (by decide) (by decide),
        r 4 1 (by decide) (by decide),
        r 4 3 (by decide) (by decide),
        r 3 6 (by decide) (by decide),
        r 4 5 (by decide) (by decide),
        r 5 4 (by decide) (by decide),
        r 5 5 (by decide) (by decide),
        r 6 3 (by decide) (by decide),
        r 6 6 (by decide) (by decide)]
    exact face_pins u v

end OrderSeven
