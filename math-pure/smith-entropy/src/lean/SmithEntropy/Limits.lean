module

public import SmithEntropy.Scale
public import SmithEntropy.Realization
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

/-! Pointwise limits are taken at fixed primes and fixed depths. Only finite sums pass through a limit. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}
open Filter Topology
variable {c : Query → ℝ} {L : Prime → ℝ} {X : ℕ → Profile}

def seen (a b : ℕ) (X : ℕ → Profile) (q : Query) (m : ℕ) :=
  (X m q : ℝ) / rank a b m

def whole (a b : ℕ) (X : ℕ → Profile) (p : Prime) (m : ℕ) :=
  (((order (bound a b m) (X m)).factorization p.val) : ℝ) / rank a b m

structure Record (a b : ℕ) (c : Query → ℝ) (L : Prime → ℝ) (X : ℕ → Profile) : Prop where
  valid : ∀ m, Valid (bound a b m) (room a b m) (X m)
  visible : ∀ q, Tendsto (seen a b X q) atTop (𝓝 (c q))
  total : ∀ p, Tendsto (whole a b X p) atTop (𝓝 (L p))

theorem fixed_depth (t : Record a b c L X) (p : Prime) (k : ℕ) :
    Tendsto (fun m => (∑ j ∈ range k, (X m (p,j) : ℝ)) / rank a b m)
      atTop (𝓝 (∑ j ∈ range k, c (p,j))) := by
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum _ (fun i _ => t.visible (p,i))

theorem charges (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    (h : Valid (bound a b m) (room a b m) (X m)) (s : Finset Prime) :
    ∑ p ∈ s, whole a b X p m * log p.val ≤ 2 * binEntropy (theta a b) := by
  let d := order (bound a b m) (X m)
  have e : 0 < d := cost_pos _ _
  have z := (scaled_cap ha hb m e).mp (h.budget _)
  apply le_trans _ z
  apply le_trans _ (div_le_div_of_nonneg_right (partial_log d s) (Nat.cast_nonneg _))
  rw [sum_div]
  apply le_of_eq
  apply sum_congr rfl
  intro p _
  rw [whole,localLog,div_mul_eq_mul_div]

theorem necessary (ha : 0 < a) (hb : 0 < b) (t : Record a b c L X) : Region a b c L := by
  constructor
  · intro q; exact ge_of_tendsto' (t.visible q) (fun m => by unfold seen;positivity)
  · intro q
    apply le_of_tendsto' (t.visible q)
    intro m
    rw [seen,←scale_rho a b m]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((t.valid m).width _)) (Nat.cast_nonneg _)
  · intro p j k e
    apply le_of_tendsto_of_tendsto' (t.visible (p,k)) (t.visible (p,j))
    exact fun m => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((t.valid m).down p e)) (Nat.cast_nonneg _)
  · intro p k
    apply le_of_tendsto_of_tendsto' (fixed_depth t p k) (t.total p)
    intro m
    rw [whole,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (partial_depth (t.valid m) p k))
      (Nat.cast_nonneg _)
  · intro s
    exact le_of_tendsto' (tendsto_finsetSum s (fun p _ => (t.total p).mul_const (log p.val)))
      (fun m => charges ha hb m (t.valid m) s)

theorem squeeze (ha : 0 < a) {z : ℝ} {f : ℕ → ℝ}
    (err : ∀ m, |f m - z| ≤ 1 / rank a b m) : Tendsto f atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : Tendsto (fun m => (rank a b m:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro m
    have t := Nat.mul_le_mul_right (m+1) ha
    apply Nat.cast_le.mpr
    unfold rank
    omega
  have k : Tendsto (fun m => 1 / (rank a b m:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k
    (fun _ => dist_nonneg) (fun m => by rw [Real.dist_eq];exact err m)

theorem sufficient (ha : 0 < a) (hb : 0 < b) (h : Region a b c L) :
    Record a b c L (fun m => solve (rank a b m) c L) :=
  ⟨schedule ha hb h,
    fun q => squeeze (b:=b) ha (fun m => (finite_accuracy ha hb h m).2.2.1 q),
    fun p => squeeze (b:=b) ha (fun m => (finite_accuracy ha hb h m).2.2.2 p)⟩

theorem limit_region (ha : 0 < a) (hb : 0 < b) :
    (∃ X, Record a b c L X) ↔ Region a b c L :=
  ⟨fun ⟨_,t⟩ => necessary ha hb t,fun h => ⟨_,sufficient ha hb h⟩⟩

end SmithEntropy.Escape
