module

public import FlagResolution.Approach
public import FlagResolution.Tail

/-! # Transferring exactness from dense sets to every real cut -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Filter Topology MeasureTheory Set

theorem bounded_table (r : ℝ) (i : Query) : ‖clipped (ramp r) i‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  cases i with
  | A a | B a | C a => exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (ramp_bounds _ _).1,
      (ramp_bounds _ _).2⟩
  | AB a b | CB a b | CA a b =>
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (le_max_right _ _),
      max_le (by linarith [(ramp_bounds r a).2,(ramp_bounds r b).2]) zero_le_one⟩
  | T a b c =>
    exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (le_max_right _ _),
      max_le (by linarith [(ramp_bounds r a).2,(ramp_bounds r b).2,(ramp_bounds r c).2])
        zero_le_one⟩

theorem target_limit {f : ℕ → ℝ → ℝ} (e : ∀ x, Tendsto (fun n => f n x) atTop (𝓝[<] x))
    (i : Query) : Tendsto (fun n => flat Q (i.move (f n))) atTop (𝓝 (flat Q i)) := by
  simp_rw [← integral_table]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun _ => (clipped_int _).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => bounded_table _ _)
  filter_upwards with r
  have l (a : ℝ) : Tendsto (fun n => ramp r (f n a)) atTop (𝓝 (ramp r a)) :=
    (show Continuous (ramp r) by unfold ramp line; fun_prop).continuousAt.tendsto.comp
      (tendsto_nhdsWithin_iff.mp (e a)).1
  cases i with
  | A a | B a | C a => exact l a
  | AB a b | CA a b | CB a b =>
    exact (((l a).add (l b)).sub tendsto_const_nhds).max tendsto_const_nhds
  | T c a b =>
    exact ((((l c).add (l a)).add (l b)).sub tendsto_const_nhds).max tendsto_const_nhds

theorem no_all (P : Law) : ¬ ∀ h > 0, exactGrid h P :=
  Grid.Profile.no_common (fun _ h => gaussian_profile h) gaussian_cont.continuousAt P

theorem no_dense {S : Set ℝ} (d : Dense S) (P : Law) : ¬ P.matchesOn (flat Q) S := by
  intro l
  obtain ⟨f,u,e⟩ := from_below d
  apply no_all P
  intro _ _ i _
  exact tendsto_nhds_unique (mean_limit e P i)
    ((target_limit e i).congr fun n => (l _ (landed (u n) i)).symm)

end FlagResolution
