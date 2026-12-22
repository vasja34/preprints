module

public import CubicLifts.ContactPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Chord lengths. The distance from the identity uses the shorter
of the positive and negative representatives in cyclic order. -/
@[expose] public section
namespace CubicLifts.Spacing
open ComplexConjugate Real
noncomputable section

def chord (q m : ℕ) := 2*Real.sin (π*m/q)
def steps {q : ℕ} [NeZero q] (x : ZMod q) := min x.val (-x).val

variable {q m d : ℕ} [NeZero q]

theorem twice_steps (x : ZMod q) : 2*steps x ≤ q := by
  by_cases hx : x = 0
  · simp [hx, steps]
  have : NeZero x := ⟨hx⟩
  rw [steps,ZMod.val_neg_of_ne_zero]
  have := x.val_lt
  omega

theorem steps_pos {x : ZMod q} (hx : x ≠ 0) : 0 < steps x := by
  have a : x.val ≠ 0 := mt (ZMod.val_eq_zero x).mp hx
  have b : (-x).val ≠ 0 := mt (ZMod.val_eq_zero _).mp (neg_ne_zero.mpr hx)
  exact lt_min (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)

theorem angle_half (h : 2*m ≤ q) : π*m/(q:ℝ) ≤ π/2 := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q)) (by norm_num)]
  have h' : 2*(m:ℝ) ≤ q := by exact_mod_cast h
  nlinarith [pi_pos]

theorem chord_pos (h₀ : 0 < m) (h : 2*m ≤ q) : 0 < chord q m := by
  unfold chord
  have hq := NeZero.pos q
  exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by positivity)
    ((angle_half h).trans_lt (by linarith [pi_pos])))

theorem chord_mono (he : d ≤ m) (h : 2*m ≤ q) : chord q d ≤ chord q m := by
  unfold chord
  have he' : (d:ℝ) ≤ m := by exact_mod_cast he
  gcongr
  refine sin_le_sin_of_le_of_le_pi_div_two ?_ (angle_half h) ?_
  · exact le_trans (by linarith [pi_pos]) (show 0 ≤ π*d/(q:ℝ) by positivity)
  · gcongr

theorem chord_small (h : 6*m ≤ q) : chord q m ≤ 1 := by
  have h₁ : π*m/(q:ℝ) ≤ π/6 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos q)) (by norm_num)]
    have h' : 6*(m:ℝ) ≤ q := by exact_mod_cast h
    nlinarith [pi_pos]
  have he := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos,show 0 ≤ π*m/(q:ℝ) by positivity])
    (by linarith [pi_pos]) h₁
  rw [sin_pi_div_six] at he
  unfold chord
  linarith

theorem chord_bounds (h : 2*m ≤ q) : 4*m/(q:ℝ) ≤ chord q m ∧ chord q m ≤ 2*π*m/q := by
  have hx : 0 ≤ π*m/(q:ℝ) := by positivity
  unfold chord
  constructor
  · calc
      _ = 2*((2/π)*(π*m/q)) := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin hx (angle_half h)) (by norm_num)
  · exact (mul_le_mul_of_nonneg_left (sin_le hx) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem raw_chord (x : ZMod q) (h : 2*x.val ≤ q) :
    ‖ZMod.stdAddChar x - 1‖ = chord q x.val := by
  have e : ZMod.stdAddChar x = Complex.exp (Complex.I * (↑(2*(π*x.val/q)) : ℂ)) := by
    have he := ZMod.stdAddChar_coe (N := q) (x.val : ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at he
    rw [he]
    push_cast
    congr 1
    ring
  rw [e,Complex.norm_exp_I_mul_ofReal_sub_one,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hs := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    ((angle_half h).trans (by linarith [pi_pos]))
  exact Real.norm_of_nonneg (mul_nonneg (by norm_num) hs)

theorem phase_chord (x : ZMod q) :
    ‖ZMod.stdAddChar x - 1‖ = chord q (steps x) := by
  have h := twice_steps x
  unfold steps at *
  rcases le_total x.val (-x).val with h'|h'
  · rw [min_eq_left h'] at h ⊢
    exact raw_chord x h
  · rw [min_eq_right h'] at h ⊢
    rw [← raw_chord _ h, AddChar.map_neg_eq_conj, ← map_one (starRingEnd ℂ),
        ← map_sub, Complex.norm_conj,map_one]

theorem difference (x y : ZMod q) :
    ‖ZMod.stdAddChar x-ZMod.stdAddChar y‖ = chord q (steps (x-y)) := by
  rw [← phase_chord,← mul_one ‖ZMod.stdAddChar (x-y)-1‖,
    ← (show ‖ZMod.stdAddChar y‖ = 1 from Circle.norm_coe _),← norm_mul,sub_mul,
    one_mul,← AddChar.map_add_eq_mul,sub_add_cancel]

end
end CubicLifts.Spacing
