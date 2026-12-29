module

public import FlagResolution.Sampler

/-! # Rounding the cap down to the nearest multiple of six -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Phase

def bins (D : ℕ) := 3*(D/6)
def upper (D : ℕ) := peak/(3*((bins D:ℝ)^2 - 4))

variable {D : ℕ} (h : 6 ≤ D)

theorem room (D : ℕ) : 2*bins D ≤ D ∧ D < 2*bins D+6 := by
  unfold bins
  omega

include h

theorem bins_ge : 3 ≤ bins D := by unfold bins; omega
theorem bins_pos : 0 < bins D := lt_of_lt_of_le (by decide) (bins_ge h)

theorem upper_pos : 0 < upper D := by
  have y : (3:ℝ) ≤ bins D := by exact_mod_cast bins_ge h
  have e : (0:ℝ) < (bins D:ℝ)^2 - 4 := by nlinarith
  exact div_pos peak_pos (by positivity)

/-- All short readings are exact. The same draw answers every real triple. -/
theorem upper_fit (K : Type) [Field K] {z : ℝ} (p : 0 ≤ z) :
    Fit (sampler K (bins_pos h)) D z (upper D) := by
  refine ⟨?_,?_,?_⟩
  · exact Filter.Eventually.of_forall fun w => by rw [dimension]; exact (room D).1
  · intro i
    by_cases e : shorter i
    · rw [shorter_exact _ _ _ e,sub_self,abs_zero]
      exact (upper_pos h).le
    cases i with
    | T c a b =>
      obtain ⟨v,l⟩ := triple (bins_pos h) K (dvd_mul_right 3 _) c a b
      rw [abs_of_nonneg v]
      exact l
    | _ => exact False.elim (e trivial)
  · intro i hi
    rw [shorter_exact _ _ _ hi,sub_self,abs_zero]
    exact mul_nonneg p (upper_pos h).le

theorem exists_fit {z : ℝ} (p : 0 ≤ z) : (attainable D z).Nonempty :=
  ⟨upper D,_,upper_fit h ℚ p⟩

theorem comparison {z : ℝ} (p : 0 ≤ z) :
    1/(8*(6*z+1)*(D:ℝ)^2) ≤ risk D z ∧ risk D z ≤ upper D :=
  ⟨risk_lower (by omega) p (exists_fit h p), risk_le (upper_fit h ℚ p)⟩

end FlagResolution
