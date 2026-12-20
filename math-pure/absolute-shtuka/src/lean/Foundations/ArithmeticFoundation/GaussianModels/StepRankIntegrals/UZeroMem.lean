-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.AevalIffMonotone
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SMembership

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
  {hQ : PlusAevalIffScaleMoveAddData Q} {h : GaussianFunctionalAxioms Q J Δ} {hf : BGtIsAdmissibleSubData Q J f} (W : (hf.aevalIffMonotone hQ h).Real)

namespace BGtIsAdmissibleSubData
theorem mem_identity (l : MemFromBlocksData Q) : W.U l = W.C.scale (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.hEqSubEqApp]
  exact congrArg W.U (by simp [BGtIsAdmissibleSubData.aevalIffMonotone, MemFromBlocksData.mv_polynomial_polynomial_steps_closed])

theorem submodule_system_identity_u_zero_mem {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q)
    (hvImpl : (MemFromBlocksData.linearIndependentEqInl v l).IsAdmissible Q) : SubmoduleSystem.Sub.isUnitGtElim v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => W.U (l i)) = f (MemFromBlocksData.linearIndependentEqInl v l) := by
  have e : ∀ φ, W.C.toLatticeSystem.logIndex (W.C.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v fun i => W.U (l i))) = f ((MemFromBlocksData.linearIndependentEqInl v l).subInProof φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (MemFromBlocksData.card_identity_aeval_iff_monotone φ v l))
  have hL := ClosedSubmoduleSystem.s_membership_to_lattice_system (ClosedSubmoduleSystem.submodule_system_membership_range_gt_rel v fun i => W.mem (l i))
    fun φ => (hf.b_gt.is_admissible_refl_le hQ.zero hvImpl φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((ClosedSubmoduleSystem.tendsto_gt_integral_identity hL).congr e) (hf.tendsto_gt_at_top_piecewise_replicate_col hQ h hvImpl)⟩

theorem is_admissible_mem_mem (l : MemFromBlocksData Q) : W.U l ∈ W.C.L Unit := by
  have := (submodule_system_identity_u_zero_mem W 1 (fun _ : Unit => l) (FilteredColumnSystem.is_admissible_in_proof (fun _ => l.mem) _)).1
  rwa [SubmoduleSystem.Sub.matrix_eq_u] at this

open Classical in
def subUZeroMem (x : PartitionPath N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem dite_eq_left_eq_u_zero_mem {x : PartitionPath N} (hx : Q x) : subUZeroMem W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem aeval_iff_identity_u_zero_mem : subUZeroMem W PartitionPath.zero = W.C.o := (dite_eq_left_eq_u_zero_mem W hQ.zero).trans W.unitInProof

theorem general_position_gt_u_zero_mem : W.C.toLatticeSystem.GeneralPositionImpl fun p : {x // Q x} × ℝ => W.C.scale p.2 (subUZeroMem W p.1.1) := by
  refine ⟨fun p => ClosedSubmoduleSystem.h_s_tendsto_mem _ (dite_eq_left_eq_u_zero_mem W p.1.2 ▸ is_admissible_mem_mem W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', heImpl⟩ := GenDirectSumSubmodulesMatrixSubCases.polynomial_eq_algebra_map (V := fun p : {x // Q x} × ℝ => W.C.scale p.2 (subUZeroMem W p.1.1))
    (U := fun p : MemFromBlocksData Q × ℝ => W.C.subInProof p.2 (W.U p.1)) (fun p => by
      have := GenDirectSumSubmodulesMatrixSubCases.l_identity_s_membership (fun p : {x // Q x} × ℝ => W.C.scale p.2 (subUZeroMem W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [aeval_iff_identity_u_zero_mem, dite_eq_left_eq_u_zero_mem W p.1.mem, ← mem_identity, ← SubmoduleSystem.Sub.n_identity W.C.o] at this) e
  exact ⟨e', heImpl ▸ he⟩

def uZeroMem : ClosedSubUZeroData Q f where
  T := W.C
  U := subUZeroMem W
  U_zero := aeval_iff_identity_u_zero_mem W
  mem _ hx := dite_eq_left_eq_u_zero_mem W hx ▸ W.mem _
  gen := general_position_gt_u_zero_mem W
  value s hs := by
    have := (submodule_system_identity_u_zero_mem W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [mem_identity W ⟨_, _, s.β _⟩, ← dite_eq_left_eq_u_zero_mem] at this
    exact this
end BGtIsAdmissibleSubData

end ArithmeticProofFramework
