-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.RenamingGroup

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace SdiffDisjointDisjointSdiffTheory

theorem renaming_eq {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S : Finset MixedAlphabetIndex} (hg : Renaming g S) (ω : SampleSpace MixedAlphabetIndex)
    {n : MixedAlphabetIndex} (hn : n ∉ S) : g ω n = ω n := congrFun (hg.1 ω) ⟨n, hn⟩

theorem valuation_bound_mv_polynomial_iff_matrix {g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S I : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hd : Disjoint S I) (ω : SampleSpace MixedAlphabetIndex) : coordinatePartition I (g ω) ω :=
  funext fun n => renaming_eq hg ω (Finset.disjoint_right.1 hd n.2)

private theorem valuation_bound_eq_mv_polynomial_iff_matrix {g h : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S T : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) (ω : SampleSpace MixedAlphabetIndex) {n : MixedAlphabetIndex} (hn : n ∉ T) :
    g (h ω) n = h (g ω) n := by
  rw [renaming_eq hh _ hn]
  by_cases hS : n ∈ S
  · exact congrFun (hg.2 _ _ (valuation_bound_mv_polynomial_iff_matrix hh hd.symm ω)) ⟨n, hS⟩
  · rw [renaming_eq hg _ hS, renaming_eq hg _ hS, renaming_eq hh _ hn]

theorem mul_identity_mv_polynomial_iff_matrix {g h : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {S T : Finset MixedAlphabetIndex} (hg : Renaming g S)
    (hh : Renaming h T) (hd : Disjoint S T) : g * h = h * g := by
  ext1 ω
  funext n
  by_cases hn : n ∈ T
  · exact (valuation_bound_eq_mv_polynomial_iff_matrix hh hg hd.symm ω (Finset.disjoint_right.1 hd hn)).symm
  · exact valuation_bound_eq_mv_polynomial_iff_matrix hg hh hd ω hn

theorem renaming_i {s g : Equiv.Perm (SampleSpace MixedAlphabetIndex)} {T T' : Finset MixedAlphabetIndex} (hg : Renaming g T)
    (sinLength : (coordinatePartition T).move s = coordinatePartition T') (hoff : (outsidePartition T).move s = outsidePartition T') : Renaming (s * g * s⁻¹) T' := by
  rw [Renaming, ← sinLength, ← hoff]
  refine ⟨fun ω => ?_, fun ω ω' hω => ?_⟩
  · change outsidePartition T (s.symm (s (g (s.symm ω)))) (s.symm ω)
    rw [s.symm_apply_apply]
    exact hg.1 _
  · change coordinatePartition T (s.symm (s (g (s.symm ω)))) (s.symm (s (g (s.symm ω'))))
    rw [s.symm_apply_apply, s.symm_apply_apply]
    exact hg.2 _ _ hω

theorem valuation_bound_bound {I J : Finset MixedAlphabetIndex} (h : I ⊆ J) : coordinatePartition J ≤ coordinatePartition I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem renaming_le {Z Z' : SamplePartition MixedAlphabetIndex} (h : Z ≤ Z') : adjoinLeSubmodule Z ≤ adjoinLeSubmodule Z' := fun _ hg ω => h (hg ω)

variable (I I' : Finset MixedAlphabetIndex)

def mvPolynomialIffMatrix (S : Finset MixedAlphabetIndex) : Subgroup (renamingGroup MixedAlphabetIndex) :=
  adjoinLeSubmodule (coordinatePartition (I ∩ I')) ⊓ (subgroupEquivRenamingGroup (S \ (I \ I'))).subgroupOf (renamingGroup MixedAlphabetIndex)

variable {I I'}

theorem valuation_bound_iff_mv_polynomial_iff_matrix {S : Finset MixedAlphabetIndex} {g : renamingGroup MixedAlphabetIndex} :
    g ∈ mvPolynomialIffMatrix I I' S ↔ g ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I')) ∧ Renaming g.1 (S \ (I \ I')) := Iff.rfl

theorem monotone_in_proof_mv_polynomial_iff_matrix : Monotone (mvPolynomialIffMatrix I I') := fun _ _ h _ hg =>
  valuation_bound_iff_mv_polynomial_iff_matrix.2 ⟨hg.1, (valuation_bound_iff_mv_polynomial_iff_matrix.1 hg).2.mono (Finset.sdiff_subset_sdiff_left _ h)⟩

theorem valuation_bound_bound_mv_polynomial_iff_matrix (S : Finset MixedAlphabetIndex) : mvPolynomialIffMatrix I I' S ≤ adjoinLeSubmodule (coordinatePartition I) := fun g hg ω => funext fun n => by
  obtain ⟨hstab, hAevalIdentityMvPolynomialIffMatrix⟩ := valuation_bound_iff_mv_polynomial_iff_matrix.1 hg
  by_cases hn : n.1 ∈ I'
  · exact congrFun (hstab ω) ⟨n, Finset.mem_inter.2 ⟨n.2, hn⟩⟩
  · exact renaming_eq hAevalIdentityMvPolynomialIffMatrix ω fun hS => (Finset.mem_sdiff.1 hS).2 (Finset.mem_sdiff.2 ⟨n.2, hn⟩)

theorem s_mem_valuation_bound (S : Finset MixedAlphabetIndex) {g : renamingGroup MixedAlphabetIndex} (hg : g ∈ adjoinLeSubmodule (coordinatePartition (I ∩ I'))) :
    ∃ s : renamingGroup MixedAlphabetIndex, s ∈ adjoinLeSubmodule (coordinatePartition I') ∧ (∀ h ∈ mvPolynomialIffMatrix I I' S, s * h = h * s) ∧
      ∃ S', s * g * s⁻¹ ∈ mvPolynomialIffMatrix I I' S' := by
  obtain ⟨T, hT⟩ := g.2
  obtain ⟨σ, size, x_identity_submodule_system, indepFunGt, supp⟩ := n_identity_mixed_alphabet_index (I \ I') (I' ∪ S ∪ T)
  obtain ⟨s, hs, -, homogeneousComponentMemMove⟩ := renaming_eq_valuation_bound σ (fun n => congrArg (· + 2) (size n)) _ supp
  have hDisjointIdentityMvPolynomialIffMatrix : ∀ {B}, B ⊆ I' ∪ S ∪ T → Disjoint ((I \ I').image σ) B := fun hB =>
    indepFunGt.mono_right (hB.trans Finset.subset_union_left)
  have comapBound : (⟨s, _, hs⟩ : renamingGroup MixedAlphabetIndex) ∈ adjoinLeSubmodule (coordinatePartition I') := valuation_bound_mv_polynomial_iff_matrix hs <|
    Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint,
      hDisjointIdentityMvPolynomialIffMatrix (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  refine ⟨⟨s, _, hs⟩, comapBound, fun h hh => Subtype.ext ?_, T.image σ, valuation_bound_iff_mv_polynomial_iff_matrix.2 ⟨?_, ?_⟩⟩
  · refine mul_identity_mv_polynomial_iff_matrix hs (valuation_bound_iff_mv_polynomial_iff_matrix.1 hh).2 (Finset.disjoint_union_left.2 ⟨Finset.disjoint_sdiff, hDisjointIdentityMvPolynomialIffMatrix ?_⟩)
    exact Finset.sdiff_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  · have wideInProof := renaming_le (valuation_bound_bound (Finset.inter_subset_right (s₁ := I))) comapBound
    exact mul_mem (mul_mem wideInProof hg) (inv_mem wideInProof)
  · have hDisjointEqDisjointLeftMvPolynomialIffMatrix : Disjoint (T.image σ) (I \ I') := Finset.disjoint_left.2 fun n hn hJImpl => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hn
      have back : σ (σ t) = t := congrArg (fun τ : Equiv.Perm MixedAlphabetIndex => τ t) x_identity_submodule_system
      exact Finset.disjoint_left.1 (hDisjointIdentityMvPolynomialIffMatrix Finset.subset_union_right) (Finset.mem_image.2 ⟨_, hJImpl, back⟩) ht
    rw [Finset.sdiff_eq_self_of_disjoint hDisjointEqDisjointLeftMvPolynomialIffMatrix]
    exact renaming_i hT (homogeneousComponentMemMove T).1 (homogeneousComponentMemMove T).2

end SdiffDisjointDisjointSdiffTheory
end ArithmeticProofFramework
