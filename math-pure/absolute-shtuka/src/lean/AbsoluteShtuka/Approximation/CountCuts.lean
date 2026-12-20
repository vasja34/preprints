module

public import AbsoluteShtuka.Approximation.QuantileSpace

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Approximation
open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice
set_option maxHeartbeats 1400000

theorem chain_dist {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a b : ℝ) :
    |val (x.step a) - val (x.step b)| = rankDistance (x.step a) (x.step b) := by
  rcases le_total a b with h|h
  · have e := x.anti h
    rw [rankDistance,sup_eq_left.mpr e,inf_eq_right.mpr e,
      abs_of_nonneg (sub_nonneg.mpr (strict_monotone_le e))]
  · have e := x.anti h
    rw [rankDistance,sup_eq_right.mpr e,inf_eq_left.mpr e,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (strict_monotone_le e))]

theorem chain_count {L : Type} [CompleteRankLattice L] (x : L2Filtration L) :
    ∃ s : Set L, s.Countable ∧ ∀ a, x.step a ∈ rankClosure s := by
  let := metricSpaceInProof (L:=L)
  have e : Isometry (fun y : Set.range x.step => val y.val) := by
    apply Isometry.of_dist_eq
    rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
    rw [Real.dist_eq,Subtype.dist_eq]
    exact chain_dist x a b
  have := e.isEmbedding.isInducing.secondCountableTopology
  obtain ⟨s,hs,cl⟩ := TopologicalSpace.IsSeparable.of_subtype (Set.range x.step)
  exact ⟨s,hs,fun a => Metric.mem_closure_iff.mp (cl (Set.mem_range_self a))⟩

theorem count_cuts {K : Type} [Field K] (A : GaussianGeometry K) :
    ∃ C : Set (A.M.Sub Unit), C.Countable ∧ A.stepSubspaces ⊆ rankClosure C := by
  obtain ⟨s,hs,cl⟩ := marked_separable A
  have := hs.to_subtype
  choose c hc hd using fun x : s => chain_count x.val
  let C := ⋃ x, c x
  refine ⟨C,Set.countable_iUnion hc,?_⟩
  have closed := L2Filtration.is_closed_membership (S:=rankClosure C) (s_inclusion_antisymm_eq C).le
  have incl : s ⊆ {x : A.M.F | ∀ a, x.step a ∈ rankClosure C} := by
    intro x hx a ε hε
    obtain ⟨y,hy,e⟩ := hd ⟨x,hx⟩ a ε hε
    exact ⟨y,Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hy⟩,e⟩
  rintro _ ⟨x,a,⟨I,hx⟩,rfl⟩
  have w : A.F x ∈ closure s := cl ⟨I,x,hx,rfl⟩
  exact (closure_minimal incl closed w) a

theorem count_generators (O : ArithmeticGaussianGeometry) :
    ∃ C : Set (O.M.Sub Unit), C.Countable ∧
      ∀ i [Fintype i] (S : O.M.Sub i), S ∈ O.M.genClosure C i := by
  obtain ⟨C,hC,h⟩ := count_cuts O.toGaussianGeometry
  refine ⟨C,hC,?_⟩
  have g : O.toGaussianGeometry.stepSubspaces ⊆ O.M.genClosure C Unit := by
    intro U e ε hε
    obtain ⟨B,u,d⟩ := h e ε hε
    exact ⟨B,.gen u,d⟩
  intro i _ S
  exact FiniteMassSubmoduleSystem.genClosure.mono g (O.dense i S)

#print axioms chain_dist
#print axioms chain_count
#print axioms count_cuts
#print axioms count_generators
end AbsoluteShtuka.Approximation
