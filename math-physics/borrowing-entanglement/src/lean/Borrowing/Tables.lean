module

public import Borrowing.RankLimits

@[expose] public section

/-! A single cluster point for the entire table. -/
noncomputable section
namespace Borrowing
open Filter Topology Real
variable {ι κ : Type*}

theorem table_cluster {u : ℕ → κ → ℝ} {a b : κ → ℝ}
    (h : ∀ n, a ≤ u n ∧ u n ≤ b) :
    ∃ x ∈ Set.Icc a b, MapClusterPt x atTop u :=
  isCompact_Icc.exists_mapClusterPt (tendsto_principal.mpr (Eventually.of_forall h))

theorem cluster_equality {u : ℕ → κ → ℝ} {x : κ → ℝ} (hx : MapClusterPt x atTop u)
    (i j : κ) (h : Tendsto (fun n => u n i-u n j) atTop (𝓝 0)) : x i = x j := by
  obtain ⟨U,hu,ht⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have hs := tendsto_pi_nhds.mp ht
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hs i).sub (hs j)) (h.mono_left hu))

theorem cluster_replication [Fintype ι] [Nonempty ι] (q : ι → ℕ) [∀ i, NeZero (q i)]
    {u : ℕ → κ → ℝ} {x : κ → ℝ} (hx : MapClusterPt x atTop u) (i j : κ) (s : ℕ)
    (h : ∀ n, |u n i-u n j| ≤ certificate s (groupDistance q (sine (n+1)))) : x i = x j := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  apply cluster_equality hx
  exact growing_columns (q:=q) (j:=k) (fun i => hk i (Finset.mem_univ _)) (fun _ => s)
    (tendsto_const_nhds.div_atTop log_rank_limit) h

end Borrowing
