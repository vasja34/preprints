-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.HyperfilterLeAtTopFinSumFinEquiv
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.TagMove
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.HFExistsFlat
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.InfiniteExistsNotMemFinset
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.TendstoGtCard
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem move_hcols_matrix (F : Flat) (hF : F.IsPositivelyHomogeneous) : Nonempty (FlatMassMoveMoveData F) := by
  obtain ⟨r, hr, hs⟩ := exists_ultrafilter_of_le F
  have h0 : MatrixMoveTagData r := ⟨hs, hr.move, hr.differential_eq_aeval_aeval, hr.add⟩
  obtain ⟨ρ⟩ := r.hcols_matrix
  obtain ⟨m⟩ := h0.le_sup_right_aeval_iff ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (MatrixTagMatrixData r I I') := fun _ _ hd => h_f_exists_flat hF hr h0 hd
  refine ⟨⟨m.W.N, h0.mass_eq m, m.F, h0.move_eq_step m, h0.sub_eq_submodule_system m, h0.add' m, infinite_exists_not_mem_finset h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E hvImpl
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have hJImpl := tendsto_gt_card h0 m w.A s ⟨fun i => ⟨(hvImpl.1 i).1, (hvImpl.1 i).2.1⟩, hvImpl.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => cardSSup (polynomialGNonneg F.toTensorValuation (inlInrLocal E j L)) s I j L) elimDistinct
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (aevalIffGaussianModels r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [cardSSup]
    · have := ((hr.tendsto_gt_elim_distinct hF s I E hvImpl (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold cardSSup; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), cardSSup (polynomialGNonneg F.toTensorValuation (inlInrLocal E j L)) s I j L ∈ U := by
    filter_upwards [inner, hJImpl (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end ArithmeticProofFramework.FlatRealization
