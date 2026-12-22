module

public import BeyondFixedMarks.Shifts

@[expose] public section

/-! Exact tail cost for the nested Gaussian construction. -/

noncomputable section
namespace BeyondFixedMarks.Escape
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison Filter Topology HeightTest HeightTest.FirstDepth
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
open BeyondFixedMarks.Local FiniteMassSubmoduleSystem
open ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

abbrev patch (k : ℕ) := A.realize p (ev A (piece k))

theorem smaller (k : ℕ) : massAt (k+1) < massAt k := by
  unfold massAt
  rw [Nat.cast_succ,pow_succ (1/2 : ℝ) (k+1),div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) (by positivity)

theorem nested (k : ℕ) : patch A p (k+1) ≤ patch A p k := by
  apply (A.realize p).monotone
  let b (j : ℕ) := (MinimalSystems.all_sizes _ (mass_interval j).1 (mass_interval j).2).choose
  change (A.F path).step (b (k+1)) ≤ (A.F path).step (b k)
  rcases le_total (b k) (b (k+1)) with h|h
  · exact (A.F path).anti h
  · have e : num A (piece k) ≤ num A (piece (k+1)) :=
      strict_mono_rank.monotone ((A.F path).anti h)
    rw [piece_rank,piece_rank] at e
    exact ((smaller k).not_ge e).elim

theorem inside_previous (k : ℕ) :
    patch A p k ≤ (place A p).scale k (partialAt A p k) := by
  cases k with
  | zero =>
    rw [Nat.cast_zero,s_identity ((partialJoin 0).val.marked A p)]
    exact (A.isPure_and_localRank_eq_rank p _).1.2.1
  | succ k =>
    have e : stage A p k ≤ partialAt A p (k+1) := by rw [partial_succ]; exact le_sup_left
    have f := (monotone_in_proof (k+1 : ℕ) ((step k).val.marked A p)
      ((partialJoin (k+1)).val.marked A p)).mpr e
    rw [shifted_step] at f
    exact (nested A p k).trans (le_sup_left.trans f)

theorem retained_slice (k : ℕ) :
    stage A p k ⊓ ceilingAt A p Unit k ≤ partialAt A p k := by
  let T := place A p
  have c := T.scale_mem_C (-(k : ℝ)) (unitAt A p) h_ss_identity_mem
  have m := ((step k).val.marked A p)
  have u := ((partialJoin k).val.marked A p)
  have g := (A.isPure_and_localRank_eq_rank p (ev A (piece k))).1
  apply (monotone_in_proof (k+1 : ℕ) ((T.C Unit).inf_mem m c) u).mp
  rw [inf_mem_hs_eq _ m c,shifted_step,← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,
    Nat.cast_succ,add_right_comm,add_neg_cancel,zero_add]
  have lo : floorAt A p Unit (k+1) ≤ T.scale 1 (unitAt A p) :=
    sub_add_cancel_sub_nonneg_le (by norm_cast; omega) h_ss_identity_mem
  have a : T.scale 1 (patch A p k) ≤ T.scale (k+1 : ℕ) (partialAt A p k) := by
    rw [Nat.cast_succ,add_comm (k : ℝ),ClosedSubmoduleSystem.single_eq_mul _ _ u]
    exact (monotone_in_proof 1 g.1 (T.scale_mem_C k _ u)).mpr (inside_previous A p k)
  have b : floorAt A p Unit (k+1) ≤ T.scale (k+1 : ℕ) (partialAt A p k) :=
    (monotone_in_proof _ h_ss_identity_mem u).mpr (increasing A p (Nat.zero_le k))
  change (patch A p k ⊔ floorAt A p Unit (k+1)) ⊓ T.scale 1 (unitAt A p) ≤ _
  rw [sup_comm,sup_inf_assoc_of_le _ lo,
    (show patch A p k ⊓ T.scale 1 (unitAt A p) = T.scale 1 (patch A p k) from
    g.2.2 1 (by norm_num)),← Nat.cast_succ]
  exact sup_le b a

theorem exact_step {w k : ℕ} (hw : w ≤ k) :
    (place A p).rel (partialAt A p (k+1)) (ceilingAt A p Unit w) =
    ENNReal.ofReal (massAt k) + (place A p).rel (partialAt A p k) (ceilingAt A p Unit w) := by
  let T := place A p
  let B := ceilingAt A p Unit w
  let C := partialAt A p k
  let V := stage A p k
  have l : C ⊔ B ≤ ceilingAt A p Unit k := sup_le (below A p k)
    (sub_add_cancel_sub_nonneg_le (neg_le_neg (by exact_mod_cast hw)) h_ss_identity_mem)
  have q : V ⊓ (C ⊔ B) = V ⊓ ceilingAt A p Unit k :=
    le_antisymm (inf_le_inf_left _ l)
      (le_inf inf_le_left ((retained_slice A p k).trans le_sup_left))
  rw [partial_succ,← T.rel_identity _ (ceilingAt A p Unit w),sup_assoc,
    T.rel_add le_sup_right le_sup_right,T.rel_identity,T.rel_identity,
    T.rel_identity_anti q]
  exact congrArg (· + T.rel C B) (beyond A p k)

theorem partial_length (w m : ℕ) :
    ((place A p).rel (partialAt A p (m+w)) (ceilingAt A p Unit w)).toReal =
    ∑ j ∈ Finset.range m, massAt (j+w) := by
  induction m with
  | zero =>
    rw [zero_add,ceilingAt,(place A p).rel_eq_zero_of_le (below A p w),ENNReal.toReal_zero,
      Finset.range_zero,Finset.sum_empty]
  | succ m ih =>
    have b : ceilingAt A p Unit w ∈ (place A p).L Unit :=
      h_s_tendsto_mem _ ((place A p).pow_mem Unit)
    rw [Nat.succ_add, exact_step A p (by omega : w ≤ m+w),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (rel_distinct_s_membership
        ((partialJoin (m+w)).val.lat A p) b),
      ENNReal.toReal_ofReal (mass_interval _).1.le,ih,add_comm,Finset.sum_range_succ]

theorem log_series : HasSum massAt (Real.log 2) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by norm_num : |(1/2 : ℝ)| < 1)
  rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,neg_neg] at h
  exact h

variable {A p} {Y : (place A p).Sub Unit}

theorem tail_cost (h : Tendsto (partialAt A p) atTop (𝓝 Y)) (w : ℕ) :
    HasSum (fun j => massAt (j+w)) (((place A p).rel Y (ceilingAt A p Unit w)).toReal) := by
  have a : Near A p Y := ⟨partialJoin,h⟩
  have b : ceilingAt A p Unit w ∈ (place A p).L Unit := h_s_tendsto_mem _ ((place A p).pow_mem Unit)
  have t := tendsto_gt_rel (h.comp (tendsto_add_atTop_nat w))
    (tendsto_const_nhds (x := ceilingAt A p Unit w))
  apply ((summable_nat_add_iff w).mpr log_series.summable).hasSum_iff_tendsto_nat.mpr
  exact ((ENNReal.tendsto_toReal (rel_distinct_s_membership a.lat b)).comp t).congr
    fun m => partial_length A p w m

theorem total_cost (h : Tendsto (partialAt A p) atTop (𝓝 Y)) :
    ((place A p).rel Y (unitAt A p)).toReal = Real.log 2 := by
  have s := tail_cost h 0
  rw [ceilingAt,Nat.cast_zero,neg_zero,s_identity h_ss_identity_mem] at s
  exact s.unique log_series

theorem move_first (h : Tendsto (partialAt A p) atTop (𝓝 Y)) (n : ℕ) (s : ℝ) :
    ¬ Raw A p (tube A p n ((place A p).scale s Y)) := by
  rintro ⟨j,_,t,S,e⟩
  have z : Y ∈ (place A p).C Unit :=
    (place A p).L_le_C _ (Near.lat (A := A) (p := p) ⟨partialJoin,h⟩)
  have b : tube A p n ((place A p).scale s Y) ≤ unitAt A p := by
    rw [← e]
    exact (A.map_realize_le p t S).trans (A.isPure_and_localRank_eq_rank p _).1.2.1
  apply unbounded h s
  apply (monotone_in_proof s z ((place A p).scale_mem_C _ _ h_ss_identity_mem)).mp
  rw [← ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem,add_neg_cancel,
    s_identity h_ss_identity_mem]
  exact le_sup_left.trans b

end BeyondFixedMarks.Escape

