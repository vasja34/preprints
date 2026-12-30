import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Observables

open Filter Topology Real
open scoped goldenRatio

def legal (f : ℕ → ℕ) (s : ℕ) :=
  f 0 = 1 ∧ f 1 = 1 ∧ ∀ j < s, ∃ a b, a < b ∧ b < j+2 ∧ f (j+2) = f a + f b

theorem distinct_bound {f : ℕ → ℕ} {s : ℕ} (h : legal f s) (i : ℕ) (hi : i ≤ s+1) :
    f i ≤ Nat.fib (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _|i
    · simp [h.1]
    rcases i with _|j
    · simp [h.2.1]
    obtain ⟨a,b,hab,hb,eq⟩ := h.2.2 j (by omega)
    rw [eq, @Nat.fib_add_two (j+1)]
    exact Nat.add_le_add
      ((ih a (by omega) (by omega)).trans (Nat.fib_mono (by omega)))
      ((ih b (by omega) (by omega)).trans (Nat.fib_mono (by omega)))

theorem threshold (s M : ℕ) :
    (∃ f, legal f s ∧ ∃ i ≤ s+1, M ≤ f i) ↔ M ≤ Nat.fib (s+2) := by
  constructor
  · rintro ⟨f,h,i,hi,hm⟩
    exact hm.trans ((distinct_bound h i hi).trans (Nat.fib_mono (by omega)))
  · intro hm
    refine ⟨fun i => Nat.fib (i+1), ⟨by decide,by decide,?_⟩,s+1,le_rfl,hm⟩
    intro j _
    exact ⟨j,j+1,by omega,by omega,@Nat.fib_add_two (j+1)⟩

theorem phi_bounds (s : ℕ) :
    φ^s ≤ (Nat.fib (s+2) : ℝ) ∧ (Nat.fib (s+2) : ℝ) ≤ φ^(s+1) := by
  induction s using Nat.twoStepInduction with
  | zero => simpa using one_lt_goldenRatio.le
  | one =>
    norm_num [goldenRatio_sq]
    constructor <;> linarith [one_lt_goldenRatio,goldenRatio_lt_two]
  | more i h g =>
    have e := goldenRatio_pow_sub_goldenRatio_pow i
    have d := goldenRatio_pow_sub_goldenRatio_pow (i+1)
    rw [@Nat.fib_add_two (i+2),Nat.cast_add]
    constructor <;> linarith

theorem ratio_limit :
    Tendsto (fun i : ℕ => (Nat.fib (i+2) : ℝ) / Nat.fib (i+1)) atTop (𝓝 φ) := by
  have p : |ψ| < 1 := by
    rw [abs_lt]
    exact ⟨neg_one_lt_goldenConj, goldenConj_neg.trans zero_lt_one⟩
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg ψ) p
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (g.comp (tendsto_add_atTop_nat 1))
  intro i
  have k : (1:ℝ) ≤ Nat.fib (i+1) := by
    exact_mod_cast (show 1 ≤ Nat.fib (i+1) from Nat.fib_mono (show 1 ≤ i+1 by omega))
  have pos : (0:ℝ) < Nat.fib (i+1) := by linarith
  simp only [Function.comp_apply,Real.dist_eq]
  rw [div_sub' pos.ne', mul_comm _ φ, fib_succ_sub_goldenRatio_mul_fib, abs_div,abs_pow,abs_of_pos pos]
  exact div_le_self (by positivity) k

end Observables
