module

public import FlagResolution.Stability

/-! # Constructing a partition with any prescribed positive cell masses -/

@[expose] public section
noncomputable section
namespace FlagResolution.Design
open Finset Filter Topology Set

theorem coverage {x : ℝ} (h : x ∈ Ico 0 I) : ∃ a : ℝ, 0 ≤ a ∧ cum a = x := by
  obtain ⟨b,u,v⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (cum_limit.eventually (lt_mem_nhds h.2))).exists
  have t := intermediate_value_Icc u cum_cont.continuousOn
    (show x ∈ Icc (cum 0) (cum b) by rw [cum_zero]; exact ⟨h.1,v.le⟩)
  obtain ⟨a,ha,e⟩ := t
  exact ⟨a,ha.1,e⟩

def quantile (x : ℝ) := if h : x ∈ Ico 0 I then (coverage h).choose else 0

theorem quantile_spec {x : ℝ} (h : x ∈ Ico 0 I) :
    0 ≤ quantile x ∧ cum (quantile x) = x := by
  rw [quantile,dite_eq_left h]
  exact (coverage h).choose_spec

theorem quantile_zero : quantile 0 = 0 := by
  have e := quantile_spec (show (0:ℝ) ∈ Ico 0 I from ⟨le_rfl,calibration_pos⟩)
  exact le_antisymm (le_of_not_gt (fun h => (cum_pos h).ne' e.2)) e.1

theorem grid_of_coordinates {n : ℕ} (f : ℕ → ℝ) (z : f 0 = 0)
    (b : ∀ i ≤ n, f i ∈ Ico 0 I) (l : ∀ i < n, f i < f (i+1)) :
    Mesh (fun i => quantile (f i)) n := by
  refine ⟨by rw [z,quantile_zero],?_⟩
  intro i hi
  apply lt_of_not_ge
  intro w
  have e := cum_mono w
  rw [(quantile_spec (b _ hi)).2,(quantile_spec (b _ hi.le)).2] at e
  exact (not_le_of_gt (l i hi)) e

def equal (n i : ℕ) := quantile (i*ideal n)

theorem inside_equal {n i : ℕ} (l : i ≤ n) : (i:ℝ)*ideal n ∈ Ico 0 I := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (ideal_pos _).le,?_⟩
  calc
    _ < size n*ideal n := mul_lt_mul_of_pos_right (by
      unfold size; exact_mod_cast Nat.lt_succ_of_le l) (ideal_pos n)
    _ = I := ideal_scale _

theorem regular (n : ℕ) : Mesh (equal n) n := by
  apply grid_of_coordinates (fun i => (i:ℝ)*ideal n) (by simp)
  · exact fun _ hi => inside_equal hi
  · exact fun i _ => mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self i) (ideal_pos _)

theorem equal_edge {n i : ℕ} (h : i ≤ n+1) : edge (equal n) n i = (i:ℝ)*ideal n := by
  rcases h.eq_or_lt with e | e
  · rw [e,finish,Nat.cast_add,Nat.cast_one]
    exact (ideal_scale _).symm
  · rw [edge,ite_eq_left (Nat.le_of_lt_succ e),equal]
    exact (quantile_spec (inside_equal (Nat.le_of_lt_succ e))).2

theorem equal_amount {n i : ℕ} (h : i ∈ range (n+1)) :
    amount (equal n) n i = ideal n := by
  have l := mem_range.mp h
  rw [amount,equal_edge (Nat.succ_le_of_lt l),equal_edge l.le,Nat.cast_succ]
  ring

theorem equal_variance (n : ℕ) : dispersion (equal n) n = 0 := by
  unfold dispersion
  rw [sum_eq_zero (fun i hi => by rw [equal_amount hi,sub_self]; norm_num),mul_zero]

end FlagResolution.Design
