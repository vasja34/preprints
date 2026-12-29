module

public import FlagResolution.ReadPhase

/-! # Exact pair readings in the random finite construction -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Scores Set
variable {m : ℕ} {r : ℝ}

theorem paired_order (hm : 0 < m) (v : Fin m → ℝ) (a b : ℝ) :
    (a+b ≤ 0 → 1 ≤ (paired v).frac a + (paired v).frac b) ∧
    (0 < a+b → (paired v).frac a + (paired v).frac b ≤ 1) := by
  let f (j : Fin m) (x : ℝ) := below (v j) x + below (-v j) x
  have c : (∑ _j : Fin m, (2:ℕ)) = 2*m := by simp [mul_comm]
  have l : 0 < (↑(2*m:ℕ):ℝ) := by positivity
  constructor
  · intro h
    have e : (paired v).lost a + (paired v).lost b ≤ 2*m := by
      change ∑ j, f j a + ∑ j, f j b ≤ _
      rw [← c,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      unfold f below
      split_ifs <;> first | decide | linarith
    have y := (div_le_one l).mpr (show ((paired v).lost a:ℝ)+(paired v).lost b ≤
      (↑(2*m:ℕ):ℝ) by exact_mod_cast e)
    rw [add_div] at y
    unfold Spectrum.frac
    linarith
  · intro h
    have e : 2*m ≤ (paired v).lost a + (paired v).lost b := by
      change _ ≤ ∑ j, f j a + ∑ j, f j b
      rw [← c,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      unfold f below
      split_ifs <;> first | decide | linarith
    have y := (one_le_div l).mpr (show (↑(2*m:ℕ):ℝ) ≤
      ((paired v).lost a:ℝ)+(paired v).lost b by exact_mod_cast e)
    rw [add_div] at y
    unfold Spectrum.frac
    linarith

theorem mean_pair (hr : 0 < r) (hm : 0 < m) (a b : ℝ) :
    (∫ u, max (frac r a u + frac r b u - 1) 0 ∂law m) =
      max (ramp r a + ramp r b - 1) 0 := by
  have w (u : Space m) := paired_order hm (score r u) a b
  rcases le_or_gt (a+b) 0 with h | h
  · have l (u : Space m) : 1 ≤ frac r a u + frac r b u := (w u).1 h
    have f : Integrable (fun u => frac r a u + frac r b u) (law m) :=
      (frac_int hm _ _).add (frac_int hm _ _)
    simp_rw [fun u => max_eq_left (sub_nonneg.mpr (l u))]
    rw [integral_sub f (integrable_const _),integral_add (frac_int hm _ _) (frac_int hm _ _),
      frac_mean hr hm,frac_mean hr hm,integral_const,probReal_univ,one_smul,
      max_eq_left (sub_nonneg.mpr (high_pair hr h))]
  · have l (u : Space m) : frac r a u + frac r b u ≤ 1 := (w u).2 h
    simp_rw [fun u => max_eq_right (sub_nonpos.mpr (l u))]
    rw [max_eq_right (sub_nonpos.mpr (low_pair hr h.le)),integral_zero]

theorem short (hr : 0 < r) (hm : 0 < m) (i : Query)
    (s : match i with | .T _ _ _ => False | _ => True) :
    response m r i = flat (ramp r) i := by
  rw [← ramp_table hr]
  cases i with
  | T => contradiction
  | A a | B a | C a => exact frac_mean hr hm a
  | AB a b | CA a b | CB a b => exact mean_pair hr hm a b

end FlagResolution.Phase
