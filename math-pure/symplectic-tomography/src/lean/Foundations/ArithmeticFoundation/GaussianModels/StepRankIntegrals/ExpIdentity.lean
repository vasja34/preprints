-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.PartitionPathsAndColumnAxioms

@[expose] public section

open Filter Topology Set
noncomputable section
namespace ArithmeticProofFramework.SkelGaussSumVertexParData

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}

def expIdentity (ρ κ : Type) : Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1

omit [Fintype ρ] [Fintype κ] in
theorem is_compact_exp_identity : IsCompact (expIdentity ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem sub_iff_exp_identity (h : IsRowAllocation v sh w) : w ∈ expIdentity ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩

theorem continuous_in_proof_exp_identity (v : Matrix ρ κ ℤ) : Continuous fun w : ρ → κ → ℝ => logWeightPlusEntropy v w := by
  unfold logWeightPlusEntropy
  fun_prop

theorem tendsto_gt_exp_identity {I : Type*} {l : Filter I} [l.NeBot] {s : I → κ → ℝ} {u : I → ρ → κ → ℝ}
    (h : ∀ᶠ i in l, IsRowAllocation v (s i) (u i)) {w : ρ → κ → ℝ} (lim : Tendsto u l (𝓝 w)) :
    IsRowAllocation v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry : ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k hvImpl => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k hvImpl)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)

theorem sum_bound_exp_identity {I : Type*} {l : Filter I} [l.NeBot] {β₀ : κ → ℝ} {J : I → (κ → ℝ) → ℝ}
    {J' : (κ → ℝ) → ℝ} {d e : I → ℝ} {d' : ℝ} (hJImpl : ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd : Tendsto d l (𝓝 d')) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J i β) ∧ IsRowAllocation v sh w ∧
      d i ≤ logWeightPlusEntropy v w + e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k * (β k - β₀ k) ≤ J' β) ∧ IsRowAllocation v sh w ∧ d' ≤ logWeightPlusEntropy v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := is_compact_exp_identity.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => sub_iff_exp_identity hi.2.1)
  obtain ⟨card_bound_card_condition, share⟩ := tendsto_gt_exp_identity (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, card_bound_card_condition, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((hJImpl β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((hJImpl β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have dimInProof := (((continuous_in_proof_exp_identity v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at dimInProof
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) dimInProof (hu.mono fun i hi => hi.2.2)

end ArithmeticProofFramework.SkelGaussSumVertexParData
