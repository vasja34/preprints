module

public import FlagResolution.MixtureGap

/-! # Selecting an increasing number of arms at negligible relative cost -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Filter Topology

def width (D : ℕ) := Nat.sqrt (D/6)
def start (D : ℕ) := D/6 - width D
def price (D : ℕ) := allowance (start D) (width D - 1)

theorem width_pos {D : ℕ} (h : 6 ≤ D) : 1 ≤ width D :=
  Nat.le_sqrt.mpr (by omega)

theorem width_le (D : ℕ) : width D ≤ D/6 := Nat.sqrt_le_self _

theorem choice {D : ℕ} (h : 6 ≤ D) (K : Type) [Field K] {z : ℝ} (p : 0 ≤ z) :
    Fit (blend K (start D) (width D-1)) D z (price D) := by
  apply mixed_fit _ _ _ _ p
  have l := width_pos h
  have u := width_le D
  unfold resolution start
  omega

theorem width_limit : Tendsto (fun D => (width D:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (6*(n*n))] with D p
  exact Nat.le_sqrt.mpr (by omega)

theorem width_small : Tendsto (fun D : ℕ => (width D:ℝ)/D) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (width_limit.const_div_atTop 1) (Filter.Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop 6] with D h
  have p : (0:ℝ) < width D := by exact_mod_cast width_pos h
  have r : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  rw [div_le_div_iff₀ r p,one_mul]
  exact_mod_cast (Nat.sqrt_le _).trans (Nat.div_le_self D 6)

theorem start_limit :
    Tendsto (fun D : ℕ => (resolution (start D):ℝ)/D) atTop (𝓝 (1/2)) := by
  have l := (bin_limit.sub (width_small.const_mul 3)).add
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 3)
  rw [mul_zero,sub_zero,add_zero] at l
  apply l.congr
  intro D
  have e : resolution (start D) + 3*width D = bins D + 3 := by
    have u := width_le D
    unfold resolution start bins
    omega
  have v : (resolution (start D):ℝ) + 3*width D = (bins D:ℝ) + 3 := by exact_mod_cast e
  rw [← mul_div_assoc,← sub_div,← add_div]
  congr 1
  linarith

theorem allowance_formula (u n : ℕ) :
    allowance u n = prefactor (resolution u) * (21/32 + 1/(96*((n:ℝ)+1))) := by
  unfold allowance areaSum
  field_simp
  ring

end FlagResolution.Phase
