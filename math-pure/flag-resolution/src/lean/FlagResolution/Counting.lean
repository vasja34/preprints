module

public import FlagResolution.Binary
public import Mathlib.Data.Set.Card

/-! # Number of distinct readings used by the binary test -/

@[expose] public section
noncomputable section
namespace FlagResolution.Chains
open Set
variable (h : ℝ) (N : ℕ)

theorem reads_finite (s : Steps) : (tests h N s).Finite := by
  have e : (⋃ j ∈ s, step h N j).Finite :=
    s.finite_toSet.biUnion (fun i _ => by simp [step,stepTests])
  exact (Finite.union (by simp [baseTests] : baseTests.Finite) e).insert _

theorem step_count (j : ℕ × ℕ) : (step h N j).ncard ≤ 6 := by
  unfold step stepTests
  iterate 5 apply le_trans (ncard_insert_le _ _); apply Nat.succ_le_succ
  rw [ncard_singleton]

theorem read_count (s : Steps) : (tests h N s).ncard ≤ 6 * (s.card+1) := by
  have a : baseTests.ncard ≤ 5 := by
    unfold baseTests
    iterate 4 apply le_trans (ncard_insert_le _ _); apply Nat.succ_le_succ
    rw [ncard_singleton]
  have b : (⋃ j ∈ s, step h N j).ncard ≤ 6*s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert,Finset.card_insert_of_notMem hi]
      apply le_trans (ncard_union_le _ _)
      have := step_count h N i
      omega
  unfold tests
  apply le_trans (ncard_insert_le _ _)
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_lt (ncard_union_le _ _)
  omega

theorem logarithmic (n : ℕ) (hn : 0 < n) :
    ∃ s : Steps, Plan s n ∧ (tests h n s).Finite ∧
      (tests h n s).ncard ≤ 6*(2*Nat.log 2 n + 1) := by
  obtain ⟨s,p,b,_⟩ := binary n hn
  exact ⟨s,p,reads_finite _ _ _,(read_count _ _ _).trans (by omega)⟩

end FlagResolution.Chains
