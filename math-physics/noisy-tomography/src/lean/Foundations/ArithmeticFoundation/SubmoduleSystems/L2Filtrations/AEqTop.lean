-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem strict_monotone_le_a_eq_top {a b : L} (h : a ≤ b) : val a ≤ val b := RealValuedLattice.strict.monotone h

theorem add_identity_a_eq_top (a b : L) : rankDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  have := RealValuedLattice.val_sup_add_val_inf a b
  rw [rankDistance]; linarith

theorem value_nonneg_a_eq_top (a b : L) : 0 ≤ rankDistance a b :=
  sub_nonneg.2 (strict_monotone_le_a_eq_top (inf_le_left.trans le_sup_left))

theorem sub_bound_l2_filtrations (a b : L) : |val a - val b| ≤ rankDistance a b := by
  have h₁ := strict_monotone_le_a_eq_top (inf_le_left : a ⊓ b ≤ a)
  have h₂ := strict_monotone_le_a_eq_top (inf_le_right : a ⊓ b ≤ b)
  rw [add_identity_a_eq_top, abs_le]
  constructor <;> linarith

theorem add_bound_a_eq_top (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) + rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    strict_monotone_le_a_eq_top (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    strict_monotone_le_a_eq_top (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := RealValuedLattice.val_sup_add_val_inf (a ⊔ b) c
  have h₄ := RealValuedLattice.val_sup_add_val_inf (a ⊓ b) c
  rw [rankDistance, rankDistance, rankDistance, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem add_bound_l2_filtrations (a b a' b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') + rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have h₁ := add_bound_a_eq_top a b a'
  have h₂ := add_bound_a_eq_top a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := rel_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := rel_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem sub_bound_a_eq_top (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ rankDistance a b := by
  have h₁ := add_bound_a_eq_top a b u
  have h₂ := value_nonneg_a_eq_top (a ⊔ u) (b ⊔ u)
  have h₃ := sub_bound_l2_filtrations (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem add_bound_a_eq_top_l2_filtrations (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := RealValuedLattice.val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := strict_monotone_le_a_eq_top le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem sub_le_add (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := sub_bound_a_eq_top u a b
  rw [rank_distance_of_le h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end RealValuedLattice

namespace CompleteRankLattice
variable {L : Type*} [CompleteRankLattice L]

theorem a_eq_bot_a_eq_top {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (RealValuedLattice.a_eq_b_directed_partial_sups bot_le (h.trans_eq CompleteRankLattice.val_bot.symm)).symm

theorem a_eq_top_l2_filtrations {a : L} (h : totalRank L ≤ val a) : a = ⊤ := RealValuedLattice.a_eq_b_directed_partial_sups le_top h

end CompleteRankLattice
end ArithmeticProofFramework
