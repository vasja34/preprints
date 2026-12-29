module

public import FlagResolution.Differences

/-! # Telescoping the weights, dimension tail and mean reciprocal dimension -/

@[expose] public section
noncomputable section
namespace FlagResolution.Grid
open Filter Finset Topology

variable {q : ℝ → ℝ} {h : ℝ}

theorem telescope {f u : ℕ → ℝ} (p : ∀ n, 0 ≤ f n) (d : ∀ n, f n = u n - u (n+1))
    (l : Tendsto u atTop (𝓝 0)) : HasSum f (u 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg p]
  simp_rw [d,sum_range_sub']
  simpa only [sub_zero] using tendsto_const_nhds (x := u 0) |>.sub l

theorem rest_zero (q : ℝ → ℝ) (h : ℝ) (j : ℕ) : rest q h j 0 = q (j*h) := by
  simp [rest]

namespace Profile
variable (p : Profile q h)
include p

theorem radius_pos (n : ℕ) : 0 < radius h n := mul_pos (by positivity) p.pos

theorem payment (j n : ℕ) :
    weight q h n * ramp (radius h n) (j*h) = rest q h j n - rest q h j (n+1) := by
  rcases lt_or_ge n j with l | l
  · rw [ramp_zero (p.radius_pos n) (by rw [radius_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt l) p.pos.le)]
    simp [rest,max_eq_right l.le,max_eq_right (by omega : n+1 ≤ j),
      Nat.sub_eq_zero_of_le l.le,Nat.sub_eq_zero_of_le (by omega : n+1 ≤ j)]
  have r := p.radius_pos n
  have u : (j:ℝ)*h ≤ radius h n := by
    rw [radius_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ n+1 by omega)) p.pos.le
  have b : -radius h n ≤ (j:ℝ)*h :=
    le_trans (neg_nonpos.mpr r.le) (mul_nonneg (by positivity) p.pos.le)
  rw [ramp_mid r b u,rest,rest,max_eq_left l,max_eq_left (by omega : j ≤ n+1),
    Nat.cast_sub l,Nat.cast_sub (by omega : j ≤ n+1)]
  have d : q (n*h) = drop q h n + q (((n+1:ℕ):ℝ)*h) := by
    rw [drop,radius_eq,sub_add_cancel]
  rw [d,weight,diff,line,radius]
  have := p.pos
  push_cast
  field_simp
  ring

theorem base_sum (j : ℕ) :
    HasSum (fun n => weight q h n * ramp (radius h n) (j*h)) (q (j*h)) := by
  rw [← rest_zero q h j]
  exact telescope (fun n => mul_nonneg (p.weight_nonneg n) (ramp_bounds _ _).1)
    (p.payment j) (p.rest_limit j)

theorem mass_step (n : ℕ) : weight q h n = 2*rest q h 0 n - 2*rest q h 0 (n+1) := by
  have := p.payment 0 n
  rw [Nat.cast_zero,zero_mul,ramp_half (p.radius_pos n)] at this
  linarith

theorem total : HasSum (weight q h) 1 := by
  have u := (p.rest_limit 0).const_mul 2
  rw [mul_zero] at u
  have e := telescope p.weight_nonneg p.mass_step u
  rw [rest_zero,Nat.cast_zero,zero_mul,p.half] at e
  norm_num at e
  exact e

theorem grid_sum {a : ℝ} (ha : a ∈ grid h) :
    HasSum (fun n => weight q h n * ramp (radius h n) a) (q a) := by
  obtain ⟨z,rfl⟩ := ha
  rcases z with j | j
  · simpa using p.base_sum j
  · have e := p.total.sub (p.base_sum (j+1))
    rw [Int.cast_negSucc,neg_mul,p.symm]
    simp_rw [fun n => ramp_symm (p.radius_pos n),mul_sub,mul_one]
    exact e

theorem reciprocal : HasSum (fun n => weight q h n * (1/((2*(n+1):ℕ):ℝ))) (drop q h 0) := by
  apply telescope _ _ p.drop_limit
  · exact fun n => mul_nonneg (p.weight_nonneg _) (by positivity)
  · intro n
    unfold weight diff
    push_cast
    field_simp

theorem tail_total (k : ℕ) : HasSum (fun i => weight q h (i+k)) (2 * rest q h 0 k) := by
  have e := (p.rest_limit 0).comp (tendsto_add_atTop_nat k)
  have l := e.const_mul 2
  rw [mul_zero] at l
  have t := telescope (f := fun i => weight q h (i+k))
    (fun i => p.weight_nonneg _) (u := fun i => 2*rest q h 0 (i+k))
    (fun i => by rw [p.mass_step,Nat.add_right_comm i 1 k]) l
  simpa only [zero_add] using t

end Profile
end FlagResolution.Grid
