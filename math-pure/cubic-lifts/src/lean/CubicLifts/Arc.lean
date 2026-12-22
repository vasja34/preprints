module

public import CubicLifts.Chords

/-! Nearest representatives, and the shortest step within a residue class. -/

@[expose] public section
namespace CubicLifts.Spacing
open Real
noncomputable section
variable {p k : ℕ} [Fact p.Prime]

theorem val_reduction (x : Level p k) : (reduce p k x).val ≤ x.val := by
  conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.val_natCast]
  exact Nat.mod_le _ _

theorem steps_reduction (x : Level p k) : steps (reduce p k x) ≤ steps x := by
  rw [steps, ← map_neg, steps]
  exact min_le_min (val_reduction x) (val_reduction (-x))

theorem nearest (k : ℕ) (r : ZMod p) :
    ∃ x : Level p k, reduce p k x = r ∧ steps x = steps r := by
  rcases le_total r.val (-r).val with h|h
  · let x : Level p k := ↑r.val
    have hx : reduce p k x = r := by simp [x]
    refine ⟨x,hx,le_antisymm ?_ (hx ▸ steps_reduction x)⟩
    rw [steps,steps,min_eq_left h]
    exact (min_le_left _ _).trans (by rw [show x = ↑r.val from rfl,ZMod.val_natCast]; exact Nat.mod_le _ _)
  · let x : Level p k := -↑(-r).val
    have hx : reduce p k x = r := by simp [x]
    refine ⟨x,hx,le_antisymm ?_ (hx ▸ steps_reduction x)⟩
    rw [steps,steps,min_eq_right h]
    apply (min_le_right _ _).trans
    rw [show x = -↑(-r).val from rfl,neg_neg,ZMod.val_natCast]
    exact Nat.mod_le _ _

theorem steps_kernel {x : Level p k} (h : reduce p k x = 0) (hx : x ≠ 0) :
    p ≤ steps x := by
  have aux : ∀ y : Level p k, reduce p k y = 0 → y ≠ 0 → p ≤ y.val := by
    intro y hy hn
    rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hn)) hy
  exact le_min (aux x h hx) (aux _ (by rw [map_neg,h,neg_zero]) (neg_ne_zero.mpr hx))

omit [Fact p.Prime] in
theorem space (k : ℕ) (hp : 5 ≤ p) : 5*p ≤ p^(k+2) := by
  have h : p^2 ≤ p^(k+2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact le_trans (by nlinarith) h

theorem step_p (k : ℕ) (hp : 5 ≤ p) : steps (p : Level p k) = p := by
  have h := space k hp
  have h₀ : (p : Level p k).val = p := ZMod.val_natCast_of_lt (by omega)
  have : NeZero (p : Level p k) := ⟨by intro e; rw [e,ZMod.val_zero] at h₀; omega⟩
  rw [steps,ZMod.val_neg_of_ne_zero,h₀]
  omega

theorem shift_p (x : Level p k) (hp : 5 ≤ p) : x ≠ x+p := by
  intro e
  have h := step_p k hp
  rw [(left_eq_add.mp e),steps,neg_zero,ZMod.val_zero,min_self] at h
  omega

theorem chord_half (q m : ℕ) [NeZero q] :
    chord q m ^ 2 = chord (2*q) m ^ 2 * (4 - chord (2*q) m ^ 2) := by
  let x := π*m/(2*(q:ℝ))
  have h : π*m/(q:ℝ) = 2*x := by dsimp [x];ring
  unfold chord
  push_cast
  rw [h,sin_two_mul]
  change (2*(2*sin x*cos x))^2 = (2*sin x)^2*(4-(2*sin x)^2)
  linear_combination 16*(sin x)^2 * sin_sq_add_cos_sq x

def gap (k : ℕ) (r s : ZMod p) := chord (p^(k+2)) p * chord (2*p^(k+2)) (steps (2*(r-s)))

theorem lengths (k : ℕ) {r s : ZMod p} (hp : 5 ≤ p) (hne : r-s ≠ s-r) :
    0 < chord (p^(k+2)) p ∧ 0 < chord (2*p^(k+2)) (steps (2*(r-s))) ∧
    chord (2*p^(k+2)) (steps (2*(r-s))) ≤ 1 := by
  have hn : 2*(r-s) ≠ 0 := by intro h; apply hne; linear_combination h
  have := twice_steps (2*(r-s))
  have h := space k hp
  exact ⟨chord_pos (by omega) (by omega), chord_pos (steps_pos hn) (by omega), chord_small (by omega)⟩

end
end CubicLifts.Spacing
