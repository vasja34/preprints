module

public import FlagResolution.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Nonnegative first and second differences at a fixed spacing -/

@[expose] public section
noncomputable section
namespace FlagResolution.Grid
open Filter Topology Finset

def drop (q : ℝ → ℝ) (h : ℝ) (n : ℕ) := q (n*h) - q (radius h n)

structure Profile (q : ℝ → ℝ) (h : ℝ) : Prop where
  pos : 0 < h
  symm : ∀ x, q (-x) = 1 - q x
  down : Antitone q
  convex : ∀ n : ℕ, drop q h (n+1) ≤ drop q h n
  last : Tendsto (fun n : ℕ => q (n*h)) atTop (𝓝 0)

def diff (q : ℝ → ℝ) (h : ℝ) (n : ℕ) := drop q h n - drop q h (n+1)
def weight (q : ℝ → ℝ) (h : ℝ) (n : ℕ) := 2*((n:ℝ)+1)*diff q h n

/-- Unpaid single-rank contribution from indices at least n, at level j. -/
def rest (q : ℝ → ℝ) (h : ℝ) (j n : ℕ) :=
  q (((max n j:ℕ):ℝ)*h) + ((n-j:ℕ):ℝ)*drop q h n

variable {q : ℝ → ℝ} {h : ℝ}

theorem radius_eq (h : ℝ) (n : ℕ) : radius h n = ((n+1:ℕ):ℝ)*h := by simp [radius]

theorem sum_drop (q : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    ∑ i ∈ range n, drop q h i = q 0 - q (n*h) := by
  unfold drop
  simp_rw [radius_eq]
  simpa using sum_range_sub' (fun i : ℕ => q (i*h)) n

namespace Profile
variable (p : Profile q h)
include p

theorem half : q 0 = 1/2 := by
  have e := p.symm 0
  rw [neg_zero] at e
  linarith

theorem nonneg (n : ℕ) : 0 ≤ drop q h n := by
  apply sub_nonneg.mpr
  exact p.down (by unfold radius; linarith [p.pos])

theorem weight_nonneg (n : ℕ) : 0 ≤ weight q h n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (p.convex n))

theorem drop_limit : Tendsto (drop q h) atTop (𝓝 0) := by
  have u := p.last.sub (p.last.comp (tendsto_add_atTop_nat 1))
  simpa only [Function.comp_def,sub_zero,← radius_eq] using! u

theorem block (n : ℕ) :
    (n:ℝ)*drop q h n ≤ 2*(q ((n/2:ℕ)*h)-q (n*h)) := by
  have e : Antitone (drop q h) := antitone_nat_of_succ_le p.convex
  have b : ∑ _i ∈ Ico (n/2) n, drop q h n ≤ ∑ i ∈ Ico (n/2) n, drop q h i :=
    sum_le_sum fun i hi => e (mem_Ico.mp hi).2.le
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,sum_Ico_eq_sub _ (Nat.div_le_self _ _),
    sum_drop,sum_drop] at b
  have c : (n:ℝ) ≤ 2*((n-n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 2*(n-n/2))
  linarith [mul_le_mul_of_nonneg_right c (p.nonneg n)]

theorem first_moment_limit : Tendsto (fun n : ℕ => (n:ℝ)*drop q h n) atTop (𝓝 0) := by
  have d : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2*n)] with j hj
    omega
  have u := (p.last.comp d).sub p.last
  have v := u.const_mul 2
  rw [sub_zero,mul_zero] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun n => mul_nonneg (by positivity) (p.nonneg n)) p.block

theorem rest_limit (j : ℕ) : Tendsto (rest q h j) atTop (𝓝 0) := by
  have u := p.last.add (p.first_moment_limit.sub (p.drop_limit.const_mul (j:ℝ)))
  rw [mul_zero,sub_zero,add_zero] at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [rest,max_eq_left hn,Nat.cast_sub hn,sub_mul]

end Profile
end FlagResolution.Grid
