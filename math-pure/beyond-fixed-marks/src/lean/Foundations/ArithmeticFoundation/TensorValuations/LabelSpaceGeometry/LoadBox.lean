-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

namespace AddSelfDivTwoLeEdivOfMulLeTheory

noncomputable def surjectiveIffValuation (p : ℤ × ℤ) : EuclideanPlane := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem injective_in_proof_load_box : Function.Injective surjectiveIffValuation := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : EuclideanPlane => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : EuclideanPlane => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem dist_eq_pow_load_box (p q : ℤ × ℤ) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [surjectiveIffValuation, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem dist_le_add_load_box (p q : ℤ × ℤ) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [dist_eq_pow_load_box, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_le_m {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [dist_eq_pow_load_box, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem dist_eq_m {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (surjectiveIffValuation p) (surjectiveIffValuation q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_eq_pow_load_box, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def evalEqUniv (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem ediv_le_ediv_le (hh : 0 < h) {t t' : ℤ} (httImpl : t ≤ t') : evalEqUniv h s t ≤ evalEqUniv h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem m_bound_load_box (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ evalEqUniv h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem m_bound_label_space_geometry (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : evalEqUniv h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem range_eq_one_load_box (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |evalEqUniv h s t - evalEqUniv h s (t + 2)| = 1 := by
  have hstepImpl (s : ℕ) : |evalEqUniv h s t - evalEqUniv h s (t + 2)| = evalEqUniv h (s + 1) t - evalEqUniv h s t := by
    have e : evalEqUniv h s (t + 2) = evalEqUniv h (s + 1) t := by
      unfold evalEqUniv
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (ediv_le_ediv_le hh (by omega))), e]
  have hlast : evalEqUniv h h t = evalEqUniv h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [evalEqUniv] using this
  rw [sum_congr rfl fun s _ => hstepImpl s, sum_range_sub fun s => evalEqUniv h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (evalEqUniv h s p.1, evalEqUniv h s p.2)

def MatrixTranslateIsSymmPhaseCases (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem MatrixTranslateIsSymmPhaseCases.dist_le_lam_load_box (hh : 0 < h) {p q : ℤ × ℤ} (hpq : MatrixTranslateIsSymmPhaseCases p q) :
    ∑ s ∈ range h, dist (surjectiveIffValuation (box h s p)) (surjectiveIffValuation (box h s q)) ≤ √2 / 2 := by
  have hCutEqMin : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using range_eq_one_load_box hh _
  refine (sum_le_sum fun s _ => dist_le_add_load_box _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, hCutEqMin, Int.cast_one, mul_one]

theorem log_bound_load_box (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, MatrixTranslateIsSymmPhaseCases (p w) (q w) ∨ MatrixTranslateIsSymmPhaseCases (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (surjectiveIffValuation (box h s (p w))) (surjectiveIffValuation (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have spanUnivLogLePow (w : W) : ∑ s ∈ range h, dist (surjectiveIffValuation (box h s (p w))) (surjectiveIffValuation (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.dist_le_lam_load_box hh
    · simpa only [dist_comm] using hw.dist_le_lam_load_box hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (surjectiveIffValuation (box h s (p w))) (surjectiveIffValuation (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (surjectiveIffValuation (box h s (p w))) (surjectiveIffValuation (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (spanUnivLogLePow w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end AddSelfDivTwoLeEdivOfMulLeTheory

end GridTensorNetworks

end ArithmeticProofFramework
