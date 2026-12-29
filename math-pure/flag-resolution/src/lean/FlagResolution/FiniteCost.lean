module

public import FlagResolution.Dyadic

/-! # Exponential lower bound on the worst finite dimension cap -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real MeasureTheory Cells

theorem tail_forces {P : Law} {d D : ℕ} (t : 0 < P.tail d) (cap : P.capped D) : d ≤ D := by
  by_contra! l
  have z : P.μ {w | d ≤ (P.run w).dim} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [cap] with w hw
    exact not_le.mpr (hw.trans_lt l)
  rw [Law.tail,Measure.real_def,z,ENNReal.toReal_zero] at t
  exact t.false

theorem unit_gap (k : ℕ) : k * Q ((k:ℝ)+1) < Q k := by
  have t := ratio_step (by norm_num : (0:ℝ) < 1) k
  rw [radius,mul_one,mul_one,← exp_natCast_mul,one_pow,mul_neg,mul_one,exp_neg] at t
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k)).trans_lt ?_
  rw [← mul_assoc,← div_eq_mul_inv]
  exact mul_lt_of_lt_one_left (gaussian_pos _)
    ((div_lt_one (exp_pos _)).mpr (by linarith [add_one_le_exp (k:ℝ)]))

theorem chain_positive (N m : ℕ) (h : m < N) :
    0 < (2*(N:ℝ))*(Q ((N:ℝ)-1) - m*Q N) := by
  have p : 0 < N := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  push_cast
  rw [add_sub_cancel_right]
  exact mul_pos (by positivity) (sub_pos.mpr
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ k by omega))
      (gaussian_nn _)).trans_lt (unit_gap k)))

namespace Chains

theorem finite_cost (n : ℕ) (P : Law) (e : P.matchesOn (flat Q) (cuts (levels n))) :
    0 < P.tail (2*2^n) := by
  have a : Close P.mean (flat Q) 0 (tests 1 (2^n) (doubles n)) := by
    intro i hi
    rw [e _ (by_doubling n hi),sub_self,abs_zero]
  have h := robust (by norm_num : (0:ℝ) < 1) gaussian_half (doubles_plan n) a
  rw [(distinct n).2,mul_zero,sub_zero,mul_one,mul_one] at h
  exact (chain_positive _ _ (Nat.lt_two_pow_self (n := n))).trans_le h

theorem worst_case (n : ℕ) :
    ∃ S : Finset ℝ, S.card = n ∧ (∀ a ∈ S, 0 < a) ∧
      ∀ (P : Law) (D : ℕ), P.matchesOn (flat Q) (cuts S) → P.capped D → 2*2^n ≤ D :=
  ⟨levels n,(distinct n).1,positive_levels n,fun P _ e c => tail_forces (finite_cost n P e) c⟩

end Chains
end FlagResolution
