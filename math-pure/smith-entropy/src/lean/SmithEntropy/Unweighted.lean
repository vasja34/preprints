module

public import SmithEntropy.ThreeLimits

@[expose] public section
noncomputable section

/-! Only weighted cost can escape to large primes. Every finite unweighted tail obeys a rank-independent bound. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}
open Filter Topology
variable {c : Query → ℝ} {L : Prime → ℝ} {X : ℕ → Profile}
variable {s : ℝ} {m d : ℕ}

theorem unweighted (ha : 0 < a) (hb : 0 < b)
    (h : Valid (bound a b m) (room a b m) (X m))
    {P : ℝ} (large : 1 < P) (t : Finset Prime) (far : ∀ p ∈ t, P < p.val) :
    ∑ p ∈ t, whole a b X p m ≤ 2 * binEntropy (theta a b) / log P := by
  rw [le_div_iff₀ (log_pos large),sum_mul]
  refine le_trans ?_ (charges ha hb m h t)
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (log_le_log (lt_trans zero_lt_one large) (far p hp).le) (by unfold whole;positivity)

theorem vanishing (a b : ℕ) :
    Tendsto (fun P : ℝ => 2 * binEntropy (theta a b) / log P) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_atTop

end SmithEntropy.Escape
