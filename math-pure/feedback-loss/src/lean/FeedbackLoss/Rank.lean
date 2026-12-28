module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section
noncomputable section
namespace FeedbackLoss

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]


open Filter Topology

theorem cut_loss {H K : L} (le : H ≤ K) (A : L) :
    val (K ⊓ A) - val (H ⊓ A) ≤ val K - val H := by
  have h : H ⊔ A ≤ K ⊔ A := sup_le_sup_right le _
  linarith [strict.monotone h, val_sup_add_val_inf H A, val_sup_add_val_inf K A]

theorem deficit_nonneg (H A B : L) (disjoint : A ⊓ B = ⊥) :
    0 ≤ val H - val (H ⊓ A) - val (H ⊓ B) := by
  have bound : (H ⊓ A) ⊓ (H ⊓ B) ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
  rw [disjoint, le_bot_iff] at bound
  have inclusion : (H ⊓ A) ⊔ (H ⊓ B) ≤ H := sup_le inf_le_left inf_le_left
  have eq := val_sup_add_val_inf (H ⊓ A) (H ⊓ B)
  rw [bound, CompleteRankLattice.val_bot] at eq
  linarith [strict.monotone inclusion]

theorem prefix_of_gate (H A B : L) (disjoint : A ⊓ B = ⊥)
    (x : ℝ) (tail : -x = val H - val (H ⊓ A) - val (H ⊓ B)) : x ≤ 0 := by
  linarith [deficit_nonneg H A B disjoint]

theorem pair_credit {low high : ℝ} (admitted : low ≤ high) :
    (high + low) - low - low = high - low ∧ 0 ≤ high - low := by
  constructor <;> linarith

theorem reduction_limit {P : Type*} [CompleteRankLattice P]
    (red : L → P) (order : Monotone red) (mass : ∀ U, val (red U) = val U)
    (G : ℕ → L) (Z : L) (converge : Tendsto (fun n => rankDistance (G n) Z) atTop (𝓝 0)) :
    Tendsto (fun n => rankDistance (red (G n)) (red Z)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => rank_distance_nonneg _ _)
    (fun _ => rank_distance_map_le order mass _ _) converge

theorem distance_repair (G K H : L) (first : H ≤ G) (second : H ≤ K)
    (same : val K = val G) {e f : ℝ} (loss : val G - val H ≤ e + f) :
    rankDistance G K ≤ 2 * (e + f) := by
  unfold rankDistance
  linarith [val_sup_add_val_inf G K, strict.monotone (le_inf first second)]

theorem repaired_partial (G : ℕ → L) (u : ℕ → ℝ)
    (step : ∀ i, rankDistance (G i) (G (i+1)) ≤ u i)
    (a b : ℕ) (ord : a ≤ b) :
    rankDistance (G a) (G b) ≤ (∑ i ∈ Finset.range b, u i) - ∑ i ∈ Finset.range a, u i := by
  induction b, ord using Nat.le_induction with
  | base => simp [rankDistance]
  | succ b _ ih =>
    rw [Finset.sum_range_succ]
    linarith [rel_triangle (G a) (G b) (G (b+1)), step b]

theorem repaired_limit (G : ℕ → L) (u : ℕ → ℝ)
    (step : ∀ i, rankDistance (G i) (G (i+1)) ≤ u i)
    (finite : Summable u) :
    ∃ K, Tendsto (fun n => rankDistance (G n) K) atTop (𝓝 0) := by
  apply exists_lim_sig
  intro ε hε
  have conv := finite.hasSum.tendsto_sum_nat
  obtain ⟨k, h⟩ := Metric.cauchySeq_iff.mp conv.cauchySeq ε hε
  refine ⟨k, fun m hm n hn => ?_⟩
  rcases le_total m n with le | le
  · have c := h n hn m hm
    rw [Real.dist_eq] at c
    exact (repaired_partial G u step m n le).trans_lt (lt_of_le_of_lt (le_abs_self _) c)
  · rw [sup_comm_inf_comm_eq]
    have c := h m hm n hn
    rw [Real.dist_eq] at c
    exact (repaired_partial G u step n m le).trans_lt (lt_of_le_of_lt (le_abs_self _) c)

theorem stable_mass (G : ℕ → L) (Z : L) (r : ℝ) (fixed : ∀ n, val (G n) = r)
    (conv : Tendsto (fun n => rankDistance (G n) Z) atTop (𝓝 0)) :
    val Z = r := by
  have t : Tendsto (fun _ : ℕ => |r - val Z|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) conv
    exact (fixed i) ▸ sub_bound (G i) Z
  have zero : |r - val Z| = 0 := tendsto_nhds_unique tendsto_const_nhds t
  exact (sub_eq_zero.mp (abs_eq_zero.mp zero)).symm

end FeedbackLoss
