module

public import FourChannels.Margins

@[expose] public section
noncomputable section

namespace FourChannels
open Quad Finset

variable {D : Type} {T : Table D} {L r ε s : ℝ} {k : ℕ}

def kept (T : Table D) (r : ℝ) (x : Quad D) : Prop := r < ‖T x‖

structure Rounded (T : Table D) (L r s : ℝ) : Prop where
  anchor : L ≤ s
  discs : ∀ x, ‖T x‖ ≤ r ∨ ‖T x - s‖ ≤ r

section
variable [Fintype D] [DecidableEq D] (h : Channel T)
include h

theorem round_two (z : D) (b : Margins (floorScale (Fintype.card D)) r ε 2)
    (p : PatternError (square T) ε) :
    Rounded T (floorScale (Fintype.card D)) r ‖T (.const z)‖ := by
  obtain ⟨a,ha⟩ := h.large z
  rw [← scale_twice] at ha
  let x := diag a z
  let c := Quad.const z
  have s : floorScale (Fintype.card D) ≤ ‖T c‖ := by
    have e := p (x.zip x) (x.zip c) (by simp [Same, zip, c, Quad.const, Quad.diag])
    have m := (norm_sub_norm_le _ _).trans e
    simp only [square_zip, norm_mul] at m
    exact anchor_square b ha m
  refine ⟨s,fun u => dichotomy s b.positive ?_⟩
  have e := p (u.zip u) (u.zip c) (by simp [Same, zip, c, Quad.const, Quad.diag])
  have hc : T c = (‖T c‖ : ℂ) := h.diagonal z z
  rw [square_zip, square_zip, hc] at e
  have f := b.factor
  norm_num at f
  change 2 * ‖T u * T u - T u * (‖T c‖ : ℂ)‖ ≤ _
  linarith

theorem round_three (z : D) (b : Margins (floorScale (Fintype.card D)) r ε 3)
    (p : PatternError (cube T) ε) :
    Rounded T (floorScale (Fintype.card D)) r ‖T (.const z)‖ := by
  obtain ⟨a,ha⟩ := h.large z
  rw [← scale_twice] at ha
  let x := diag a z
  let c := Quad.const z
  have s : floorScale (Fintype.card D) ≤ ‖T c‖ := by
    have e := p (x.zip (x.zip x)) (x.zip (c.zip c)) (by simp [Same, zip, c, Quad.const, Quad.diag])
    have m := (norm_sub_norm_le _ _).trans e
    simp only [cube_zip, norm_mul] at m
    exact anchor_cube b (norm_nonneg _) ha m
  refine ⟨s,fun u => dichotomy s b.positive ?_⟩
  have e := p (u.zip (u.zip c)) (u.zip (c.zip c)) (by simp [Same, zip, c, Quad.const, Quad.diag])
  have hc : T c = (‖T c‖ : ℂ) := h.diagonal z z
  rw [cube_zip, cube_zip, ← sub_mul, norm_mul] at e
  have v := (mul_le_mul_of_nonneg_left s (norm_nonneg _)).trans e
  rw [hc] at v
  have f := b.factor
  norm_num at f
  change 2 * ‖T u * T u - T u * (‖T c‖ : ℂ)‖ ≤ _
  apply le_of_mul_le_mul_right _ b.positive
  linarith

end

namespace Rounded
variable (u : Rounded T L r s) (b : Margins L r ε k)

include u in
theorem good {x : Quad D} (hx : kept T r x) : ‖T x - s‖ ≤ r :=
  (u.discs x).resolve_left (not_le.mpr hx)

include u b in
theorem lower {x : Quad D} (hx : kept T r x) : L/2 ≤ ‖T x‖ := by
  have h : ‖(s : ℂ)‖ - ‖T x‖ ≤ r := by
    exact (norm_sub_norm_le _ _).trans (by simpa [norm_sub_rev] using u.good hx)
  rw [Complex.norm_of_nonneg (b.positive.le.trans u.anchor)] at h
  linarith [u.anchor,b.half]

include u b in
theorem unique_anchor (z : D) (hs : ‖T (.const z)‖ = s) : kept T r (.const z) := by
  unfold kept
  rw [hs]
  linarith [u.anchor,b.half,b.positive]

section
variable [Fintype D] [DecidableEq D] (h : Channel T)
include u b h

theorem corners (a c i j : D) (he : kept T r ⟨a,c,i,j⟩) :
    kept T r (.diag a i) ∧ kept T r (.diag c j) := by
  have l := b.choinorm.trans_le
    (pow_le_pow_left₀ (by linarith [b.positive]) (u.lower b he) 2)
  refine ⟨l.trans_le (h.row_le a c i j),l.trans_le ?_⟩
  exact (h.minor a c i j).trans (mul_le_of_le_one_left (norm_nonneg _) (h.diag_le a i))

theorem trace_zero (hsmall : (Fintype.card D : ℝ) * r < L)
    (a i j : D) (hne : i ≠ j) : ¬ kept T r ⟨a,a,i,j⟩ := by
  classical
  intro ha
  let f (c : D) : ℂ := T ⟨c,c,i,j⟩
  let g (c : D) : ℝ := if kept T r ⟨c,c,i,j⟩ then s else 0
  have hn : ∀ c, 0 ≤ g c := by
    intro c
    unfold g
    split
    · exact b.positive.le.trans u.anchor
    · exact le_rfl
  have hv : s ≤ ∑ c, g c := by
    have va : g a = s := ite_eq_left ha
    exact va.symm.le.trans (single_le_sum (f := g) (fun x _ => hn x) (mem_univ _))
  have hm : ‖∑ x, (f x - (g x : ℂ))‖ ≤ (Fintype.card D : ℝ) * r := by
    refine (norm_sum_le _ _).trans ?_
    have he : ∀ c, ‖f c - (g c : ℂ)‖ ≤ r := by
      intro c
      unfold f g
      split
      · exact u.good ‹_›
      · simpa using le_of_not_gt (show ¬ (r < ‖T ⟨c,c,i,j⟩‖) from ‹_›)
    simpa using sum_le_sum (s := univ) (fun x _ => he x)
  have hf : ∑ x, f x = 0 := by simpa [f, hne] using h.trace i j
  rw [sum_sub_distrib, hf, zero_sub, norm_neg, ← Complex.ofReal_sum,
    Complex.norm_of_nonneg (sum_nonneg (fun x _ => hn x))] at hm
  exact (not_le.mpr hsmall) ((u.anchor.trans hv).trans hm)

end
end Rounded

theorem Margins.trace_margin {d : ℕ} (hd : 2 ≤ d) (b : Margins (floorScale d) r ε k) :
    (d : ℝ)*r < floorScale d := by
  have t := mul_le_mul_of_nonneg_left b.small (Nat.cast_nonneg (α := ℝ) d)
  have f := congrArg (fun x => x * floorScale d) (scale_mul hd)
  nlinarith only [t,f,b.positive]

end FourChannels
