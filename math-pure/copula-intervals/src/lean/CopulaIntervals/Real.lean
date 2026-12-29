module

public import CopulaIntervals.Seven
public import CopulaIntervals.Rounding
public import Mathlib.Tactic.NormNum

@[expose] public section

/- The witness and competitors are real cumulative tables. -/
namespace OrderSeven
open Prefix

noncomputable def half (i j : ℕ) : ℝ := (twice i j : ℝ)/2

theorem half_is_copula : RealCopula 7 half := by
  constructor
  · intro i h
    obtain ⟨a,b,c,d⟩ := doubled_margins i h
    unfold half
    rw [a,b,c,d]
    push_cast
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro i j k l a b c d
    have t : (0:ℝ) ≤ (twice i k : ℝ) + twice j l - twice i l - twice j k := by
      exact_mod_cast doubled_positive i j k l a b c d
    unfold half
    linarith

theorem half_inside : Within 7 lo hi half := by
  intro i j h k
  obtain ⟨r,s⟩ := feasible.2.2 i j h k
  have p : 2 * (lo i j : ℝ) ≤ (twice i j : ℝ) := by exact_mod_cast r
  have q : (twice i j : ℝ) ≤ 2 * (hi i j : ℝ) := by exact_mod_cast s
  unfold half
  constructor <;> linarith

def Pins (f : Grid ℝ) : Prop :=
  f 1 1 = 0 ∧
  f 1 4 = 1 ∧
  f 2 2 = 1 ∧
  f 2 3 = 1 ∧
  f 3 2 = 1 ∧
  f 3 4 = 2 ∧
  f 4 1 = 1 ∧
  f 4 3 = 2 ∧
  f 3 6 = 3 ∧
  f 4 5 = 3 ∧
  f 5 4 = 3 ∧
  f 5 5 = 4 ∧
  f 6 3 = 3 ∧
  f 6 6 = 5


theorem inside_pinned {f : Grid ℝ} (h : Within 7 lo hi f) : Pins f := by
  have one (i j : ℕ) (z : ℤ) (a : i ≤ 7) (b : j ≤ 7) (u : lo i j = z) (v : hi i j = z) :
      f i j = (z : ℝ) := by
    have r := h i j a b
    rw [u,v] at r
    exact le_antisymm r.2 r.1
  unfold Pins
  refine ⟨by simpa using one 1 1 0 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 1 4 1 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 2 2 1 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 2 3 1 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 3 2 1 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 3 4 2 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 4 1 1 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 4 3 2 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 3 6 3 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 4 5 3 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 5 4 3 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 5 5 4 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 6 3 3 (by decide) (by decide) (by decide) (by decide),
          by simpa using one 6 6 5 (by decide) (by decide) (by decide) (by decide)⟩


theorem pinned_value {f : Grid ℝ} (hf : RealCopula 7 f) (h : Pins f) :
    2 * f 3 3 = 3 := by
  obtain ⟨r11,r14,r22,r23,r32,r34,r41,r43,r36,r45,r54,r55,r63,r66⟩ := h
  apply le_antisymm
  · linarith [hf.2 1 2 1 2 (by decide) (by decide) (by decide) (by decide),
      hf.2 1 2 2 3 (by decide) (by decide) (by decide) (by decide),
      hf.2 1 2 3 4 (by decide) (by decide) (by decide) (by decide),
      hf.2 2 3 1 2 (by decide) (by decide) (by decide) (by decide),
      hf.2 2 3 3 4 (by decide) (by decide) (by decide) (by decide),
      hf.2 3 4 1 2 (by decide) (by decide) (by decide) (by decide),
      hf.2 3 4 2 3 (by decide) (by decide) (by decide) (by decide)]
  · linarith [hf.2 3 4 3 4 (by decide) (by decide) (by decide) (by decide),
      hf.2 3 4 4 5 (by decide) (by decide) (by decide) (by decide),
      hf.2 3 4 5 6 (by decide) (by decide) (by decide) (by decide),
      hf.2 4 5 3 4 (by decide) (by decide) (by decide) (by decide),
      hf.2 4 5 5 6 (by decide) (by decide) (by decide) (by decide),
      hf.2 5 6 3 4 (by decide) (by decide) (by decide) (by decide),
      hf.2 5 6 4 5 (by decide) (by decide) (by decide) (by decide),
      hf.2 5 6 5 6 (by decide) (by decide) (by decide) (by decide)]


theorem every_real_value (f : Grid ℝ) (hf : RealCopula 7 f) (h : Within 7 lo hi f) :
    f 3 3 = 3/2 := by
  linarith [pinned_value hf (inside_pinned h)]

theorem obstruction :
    (∃ f : Grid ℝ, RealCopula 7 f ∧ Within 7 lo hi f) ∧
    (∀ f : Grid ℝ, RealCopula 7 f → Within 7 lo hi f → f 3 3 = 3/2) ∧
    (∀ u : ℤ, 0 ≤ u → ((∃ f : Table, Margin f u ∧ Positive f ∧ Fits f u) ↔ 2 ∣ u)) :=
  ⟨⟨half, half_is_copula, half_inside⟩, every_real_value, exact_scales⟩

end OrderSeven
