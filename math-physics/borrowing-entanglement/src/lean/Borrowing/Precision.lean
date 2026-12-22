module

public import Borrowing.Normalize
public import Borrowing.Bisect

@[expose] public section

/-! Exact comparisons, finite log brackets and the error of the normalized result. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ} {x y η : ℝ}

theorem branch_isometry (w z : Catalyst n) (p : Spectrum m) :
    lengthOf (fun i => product w p i - product z p i) = lengthOf (fun i => w i - z i) := by
  unfold lengthOf
  rw [← Equiv.sum_comp finProdFinEquiv _,Fintype.sum_prod_type]
  simp only [product,Equiv.symm_apply_apply,← sub_mul,mul_pow,sq_sqrt (p.nonneg _),
    ← mul_sum,p.unit,mul_one]

theorem branch_contraction (w z : Catalyst n) (p : Spectrum m) :
    lengthOf (fun i => branch w p i - branch z p i) ≤ lengthOf (fun i => w i - z i) :=
  (sqrt_le_sqrt (sorting_contraction (product_nonneg w p)
    (product_nonneg z p))).trans_eq (branch_isometry _ _ _)

theorem cost_lipschitz (w z : Catalyst n) (r p : Spectrum m) :
    |cost w r p - cost z r p| ≤ 2*lengthOf (fun i => w i-z i) := by
  have h := length_delta (fun i => branch w r i - branch w p i)
    (fun i => branch z r i - branch z p i)
  have he : (fun i => (branch w r i - branch w p i) - (branch z r i - branch z p i)) =
      fun i => (branch w r i - branch z r i) - (branch w p i - branch z p i) := by
    funext i; ring
  rw [he] at h
  exact (h.trans (length_sub _ _)).trans
    ((add_le_add (branch_contraction w z r) (branch_contraction w z p)).trans_eq (two_mul _).symm)

theorem relative_level (h : |y-x| ≤ η) :
    |level x-level y| ≤ (exp (η/2)-1)*level x := by
  have h1 : level y ≤ exp (η/2)*level x := by
    rw [level,level,← exp_add,exp_le_exp]
    linarith only [(abs_le.mp h).1]
  have h2 : level x ≤ exp (η/2)*level y := by
    rw [level,level,← exp_add,exp_le_exp]
    linarith only [(abs_le.mp h).2]
  rw [abs_le]
  refine ⟨by linarith only [h1],?_⟩
  rcases le_total x y with he|he
  · have hh := level_le.mpr he
    have hc : 0 ≤ exp (η/2)-1 := sub_nonneg.mpr
      (one_le_exp_iff.mpr (by linarith only [h,abs_nonneg (y-x)]))
    linarith only [h2,mul_le_mul_of_nonneg_left hh hc]
  have hv := level_le.mpr he
  have hc : 1 ≤ exp (η/2) := one_le_exp_iff.mpr (by linarith only [h,abs_nonneg (y-x)])
  linarith only [hv,mul_le_mul_of_nonneg_right hc (level_positive x).le]

def roundedProfile (x : Fin n → ℝ) [NeZero n] : Catalyst n :=
  normalizeList (fun i => level (x i)) (fun _ => (level_positive _).le)
    (sqrt_pos.mpr (sum_pos (fun i _ => pow_pos (level_positive (x i)) _) univ_nonempty))

theorem approximation_length (k : ℕ) (x : Fin n → ℝ) (hη : 0 ≤ η)
    (h : ∀ i, |x i-massLog k i| ≤ η) :
    lengthOf (fun i => entry k i - level (x i)) ≤
      (exp (η/2)-1)*lengthOf (entry k : Fin n → ℝ) := by
  have hc := sub_nonneg.mpr (one_le_exp_iff.mpr (div_nonneg hη (by norm_num : (0:ℝ) ≤ 2)))
  rw [← abs_of_nonneg hc,← length_scale]
  apply sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  exact sq_le_sq.mpr ((relative_level (h i)).trans (le_abs_self _))

theorem rounded_cost [NeZero n] (k : ℕ) (x : Fin n → ℝ) (r p : Spectrum m) (hη : 0 ≤ η)
    (h : ∀ i, |x i-massLog k i| ≤ η) :
    |cost (profile k n) r p - cost (roundedProfile x) r p| ≤ 4*(exp (η/2)-1) := by
  have hu : 0 < lengthOf (entry k : Fin n → ℝ) := sqrt_pos.mpr (mass_energy_positive k n)
  have hw (i : Fin n) : entry k i = lengthOf (entry k : Fin n → ℝ) * profile k n i :=
    (mul_div_cancel₀ _ hu.ne').symm
  have hg := normalization_stable (profile k n) (roundedProfile x) hw
    (v:=fun i => level (x i)) (normalized_entry _ _)
  apply (cost_lipschitz _ _ _ _).trans
  apply le_of_mul_le_mul_left _ hu
  linarith only [hg,approximation_length k x hη h]

theorem bisection_cost [NeZero n] (k : ℕ) [NeZero k] (r p : Spectrum m) (hη : 0 < η) :
    |cost (profile k n) r p - cost (roundedProfile (n:=n) (logApprox k η)) r p| ≤
      4*(exp (η/4)-1) := by
  have h := rounded_cost (n:=n) k (logApprox k η) r p
    (show 0 ≤ η/2 by positivity) (log_approximation k hη)
  rwa [show η/2/2 = η/4 by ring] at h

end Borrowing
