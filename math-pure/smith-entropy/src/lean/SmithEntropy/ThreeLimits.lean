module

public import SmithEntropy.Travel

@[expose] public section
noncomputable section

/-! All three limits are prescribed on a single sequence. No exchange of an infinite prime sum and a limit is used. -/

namespace SmithEntropy.Escape

open Finset Real Layers
variable {a b N r B : ℕ} {x : Profile}
open Filter Topology
variable {c : Query → ℝ} {L : Prime → ℝ} {X : ℕ → Profile}
variable {s : ℝ} {m d : ℕ}

theorem grows (ha : 0 < a) (b : ℕ) :
    Tendsto (fun m => (rank a b m:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  have t := Nat.mul_le_mul_right (n+1) ha
  apply Nat.cast_le.mpr
  unfold rank
  omega

theorem log_error (ha : 0 < a) (b : ℕ) :
    Tendsto (fun m => log (2*(rank a b m:ℝ))/rank a b m) atTop (𝓝 0) := by
  have z : Tendsto (fun m => log (rank a b m:ℝ)/rank a b m) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (grows ha b)
  have y : Tendsto (fun m => log (2:ℝ)/rank a b m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (grows ha b)
  have e := y.add z
  rw [add_zero] at e
  apply e.congr
  intro n
  have pos : (0:ℝ) < rank a b n := by exact_mod_cast (rank_pos (b:=b) ha n)
  rw [log_mul two_ne_zero pos.ne',add_div]

theorem fixed_prime (ha : 0 < a) (hb : 0 < b) (h : Triple a b c L s)
    (all : ∀ m, Approx a b c L s m (X m)) (p : Prime) :
    Tendsto (whole a b X p) atTop (𝓝 (L p)) := by
  apply ((sufficient ha hb h.regular).total p).congr'
  filter_upwards [eventually_ge_atTop p.val] with m hm
  obtain ⟨q,lo,_,eq⟩ := (all m).valuations
  have ne : p ≠ q := by
    intro same
    subst q
    unfold rank at lo
    have z := Nat.mul_le_mul_right (m+1) ha
    omega
  rw [whole,whole,eq p ne,h.regular.value _ (schedule ha hb h.regular _) _]

theorem realize_all (ha : 0 < a) (hb : 0 < b) (h : Triple a b c L s) :
    ∃ X, Record a b c L X ∧ Tendsto (overall a b X) atTop (𝓝 s) ∧
      ∀ m, Approx a b c L s m (X m) := by
  choose Y hy using one_prime ha hb h
  refine ⟨Y,⟨fun m => (hy m).valid,?_,fixed_prime ha hb h hy⟩,?_,hy⟩
  · intro q
    apply squeeze (b:=b) ha
    intro m
    exact rounding_error (rank_pos ha _) (h.regular.nonneg q) ((hy m).close q).1
      ((hy m).close q).2
  · have t := (log_error ha b).const_sub s
    rw [sub_zero] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds
      (fun i => (hy i).band.1) (fun i => (hy i).band.2)

theorem three_limits (ha : 0 < a) (hb : 0 < b) :
    (∃ X, Record a b c L X ∧ Tendsto (overall a b X) atTop (𝓝 s)) ↔ Triple a b c L s := by
  constructor
  · rintro ⟨Y,r,e⟩
    refine ⟨necessary ha hb r,fun t => ?_,le_of_tendsto' e (fun m =>
      (scaled_cap ha hb m (cost_pos _ _)).mp ((r.valid m).budget _))⟩
    apply le_of_tendsto_of_tendsto'
      (tendsto_finsetSum t (fun p _ => (r.total p).mul_const (log p.val))) e
    intro m
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (partial_log (order (bound a b m) (Y m)) t) (Nat.cast_nonneg _))
    rw [sum_div]
    apply le_of_eq
    exact sum_congr rfl (fun p _ => by rw [whole,localLog,div_mul_eq_mul_div])
  · intro h
    obtain ⟨Y,r,e,_⟩ := realize_all ha hb h
    exact ⟨Y,r,e⟩

theorem no_fixed_trace (ha : 0 < a) (hb : 0 < b) (lo : 0 ≤ s)
    (hi : s ≤ 2 * binEntropy (theta a b)) :
    ∃ X, Record a b 0 0 X ∧ Tendsto (overall a b X) atTop (𝓝 s) := by
  apply (three_limits ha hb).mpr
  exact ⟨⟨by simp,fun _ => by simp [rho];positivity,fun _ _ _ _ => le_rfl,by simp,
      fun t => by simpa using lo.trans hi⟩,fun t => by simpa using lo,hi⟩

end SmithEntropy.Escape
