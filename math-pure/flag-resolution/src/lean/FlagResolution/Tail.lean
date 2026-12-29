module

public import FlagResolution.Decay
public import FlagResolution.Counting

/-! # Two-sided bounds and equivalent tails as the dimension cutoff grows -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Filter Topology MeasureTheory

def exactGrid (h : ℝ) (P : Law) := P.matchesOn (flat Q) (grid h)
def tails (h : ℝ) (k : ℕ) := {t | ∃ P, exactGrid h P ∧ t = P.tail (2*(k+1))}
def cheapest (h : ℝ) (k : ℕ) := sInf (tails h k)
def leading (h : ℝ) (k : ℕ) := 2*((k:ℝ)+1)*Q (k*h)
def lower (h : ℝ) (k : ℕ) := 2*((k:ℝ)+1)*(Q (k*h) - k*Q (radius h k))

theorem lead_pos (h : ℝ) (k : ℕ) : 0 < leading h k :=
  mul_pos (by positivity) (gaussian_pos _)

variable {h : ℝ} (hh : 0 < h)

theorem lower_all {P : Law} (e : exactGrid h P) (hh : 0 < h) (k : ℕ) :
    lower h k ≤ P.tail (2*(k+1)) :=
  Chains.sequential_bound hh gaussian_half e k (gaussian_nn _)

include hh

theorem lower_inf (k : ℕ) : lower h k ≤ cheapest h k := by
  have e := (gaussian_profile hh).exact_law ℚ
  refine le_csInf ⟨_,_,e,rfl⟩ ?_
  rintro t ⟨P,ep,rfl⟩
  exact lower_all ep hh _

theorem inf_le {P : Law} (e : exactGrid h P) (k : ℕ) :
    cheapest h k ≤ P.tail (2*(k+1)) := by
  have b : BddBelow (tails h k) := by
    refine ⟨lower h k,?_⟩
    rintro t ⟨p,u,rfl⟩
    exact lower_all u hh _
  exact csInf_le b ⟨_,e,rfl⟩

theorem price (K : Type) [Field K] (k : ℕ) :
    ((gaussian_profile hh).law K).tail (2*(k+1)) =
      leading h k - 2*k*Q (radius h k) := (gaussian_profile hh).tail K k

theorem ratio_bound (k : ℕ) :
    1 - k*exp (-(h^2)) ^ k ≤ lower h k / leading h k := by
  rw [le_div_iff₀ (lead_pos h k),lower,leading]
  have u := mul_le_mul_of_nonneg_left (ratio_step hh k) (Nat.cast_nonneg k)
  have t := mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 2*((k:ℝ)+1))
  linarith

theorem sandwich (K : Type) [Field K] (k : ℕ) :
    1 - k*exp (-(h^2)) ^ k ≤ cheapest h k / leading h k ∧
    cheapest h k / leading h k ≤ ((gaussian_profile hh).law K).tail (2*(k+1)) / leading h k ∧
    ((gaussian_profile hh).law K).tail (2*(k+1)) / leading h k ≤ 1 := by
  refine ⟨(ratio_bound hh k).trans (div_le_div_of_nonneg_right
    (lower_inf hh k) (lead_pos h k).le),div_le_div_of_nonneg_right
    (inf_le hh ((gaussian_profile hh).exact_law K) k) (lead_pos h k).le,?_⟩
  rw [div_le_one (lead_pos h k),price hh]
  exact sub_le_self _ (mul_nonneg (by positivity) (gaussian_nn _))

theorem correction_zero :
    Tendsto (fun k : ℕ => 1 - k*exp (-(h^2)) ^ k) atTop (𝓝 1) := by
  have x : |exp (-(h^2))| < 1 := by
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  simpa only [sub_zero] using (tendsto_self_mul_const_pow_of_abs_lt_one x).const_sub 1

theorem tail_limit :
    Tendsto (fun k => cheapest h k / leading h k) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (correction_zero hh) tendsto_const_nhds
    (fun k => (sandwich hh ℚ k).1)
    (fun k => (sandwich hh ℚ k).2.1.trans (sandwich hh ℚ k).2.2)

theorem witness_limit (K : Type) [Field K] :
    Tendsto (fun k => ((gaussian_profile hh).law K).tail (2*(k+1)) / leading h k) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (tail_limit hh) tendsto_const_nhds
    (fun k => (sandwich hh K k).2.1) (fun k => (sandwich hh K k).2.2)

theorem eventually_forced :
    ∀ᶠ k : ℕ in atTop, 0 < lower h k := by
  filter_upwards [(correction_zero hh).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with k hk
  exact (div_pos_iff_of_pos_right (lead_pos h k)).mp (lt_of_lt_of_le hk (ratio_bound hh k))

theorem unbounded {P : Law} (e : exactGrid h P) (D : ℕ) : ¬ P.capped D := by
  intro c
  obtain ⟨k,v,l⟩ := ((eventually_forced hh).and (eventually_ge_atTop D)).exists
  have m := v.trans_le (lower_all e hh _)
  have z : P.μ {w | 2*(k+1) ≤ (P.run w).dim} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [c] with w hw
    omega
  rw [Law.tail,Measure.real_def,z,ENNReal.toReal_zero] at m
  exact lt_irrefl _ m

end FlagResolution
