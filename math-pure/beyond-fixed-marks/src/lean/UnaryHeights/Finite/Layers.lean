module

public import UnaryHeights.Finite.Normal
public import UnaryHeights.Comparison.Scale

@[expose] public section

/-! The divided graph stays rational. Its image need not be a lattice. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open IntegralRealization RankComparison MarkedSystem.LocalCore Matrix
open scoped ENNReal

variable {i j : Type} [Fintype i] [Fintype j]

namespace Presentation

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def divide (U : Presentation j) : Presentation j := by
  classical
  exact ⟨U.vars ⊕ j, sndZ U.vars j, relation U.term (RankComparison.full j) U.out (pI p j)⟩

theorem divided (U : Presentation j) :
    (place A p).scale 1 ((U.divide p).value A p) =
      U.value A p ⊓ (place A p).scale 1 ((place A p).o.pow j) := by
  classical
  have g := A.map_smul_eq_scale_padicValInt p _ ((U.divide p).closed A p) p.val
    (Int.natCast_ne_zero.mpr p.2.ne_zero)
  rw [padicValInt.self p.2.one_lt, Nat.cast_one] at g
  rw [← g]
  unfold value divide
  dsimp only
  change Sub.map (pI p j) _ = _
  rw [eval_relation, map_inf_comap, p_i_local, full_ev, ArithmeticGaussianGeometry.realize_top,
    inf_comm]

def amount (U : Presentation j) (n : ℕ) : ℝ≥0∞ :=
  (place A p).rel (U.value A p) ((place A p).scale n ((place A p).o.pow j))

theorem finite (U : Presentation j) (n : ℕ) : amount A p U n ≠ ⊤ := by
  let T := place A p
  have b := T.rel_bound_trans (U.value A p) (T.o.pow j) (T.scale n (T.o.pow j))
  rw [T.rel_eq_zero_of_le (U.bounded A p), zero_add] at b
  exact ne_top_of_le_ne_top (rel_distinct_s_membership (T.pow_mem j)
    (h_s_tendsto_mem n (T.pow_mem j))) b

theorem zero (U : Presentation j) : amount A p U 0 = 0 := by
  rw [amount, Nat.cast_zero, s_identity h_ss_identity_mem]
  exact (place A p).rel_eq_zero_of_le (U.bounded A p)

theorem split {T : ClosedSubmoduleSystem} {V W : T.Sub j} (X : T.Sub j) (h : W ≤ V) :
    T.rel X W = T.rel X V + T.rel (X ⊓ V) W := by
  have d : T.rel (X ⊓ V) (X ⊓ W) = T.rel (X ⊓ V) W :=
    T.rel_identity_anti (by rw [← inf_assoc, inf_eq_left.mpr inf_le_left])
  rw [← T.rel_inf X W, T.rel_add (inf_le_inf_left X h) inf_le_left, T.rel_inf, d]

theorem next (U : Presentation j) (n : ℕ) :
    amount A p U (n+1) = amount A p U 1 + amount A p (U.divide p) n := by
  let T := place A p
  have h : T.scale (↑(n+1 : ℕ)) (T.o.pow j) ≤ T.scale 1 (T.o.pow j) :=
    sub_add_cancel_sub_nonneg_le (by exact_mod_cast Nat.succ_pos n) h_ss_identity_mem
  have e : T.scale (↑(n+1 : ℕ)) (T.o.pow j) = T.scale 1 (T.scale n (T.o.pow j)) := by
    rw [Nat.cast_succ, add_comm, ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem]
  unfold amount
  rw [split _ h, ← divided, e, ClosedSubmoduleSystem.rel_eq_enn_real _
    ((U.divide p).closed A p) (T.scale_mem_C _ _ h_ss_identity_mem), Nat.cast_one]

theorem first (U : Presentation j) :
    (amount A p U 1).toReal = IntegralRealization.localRank A p U.out (ev A U.term) := by
  rw [amount, value, IntegralRealization.localRank, ArithmeticGaussianGeometry.realize_top, Nat.cast_one]

/-- A specified null observation lets a short list use a fixed number of slots. -/
def blank : Probe := row (0 : Matrix Unit Unit ℤ) (RankComparison.full Unit)

theorem blank_zero : RankComparison.read A p blank = 0 := by
  rw [blank, read_row]
  unfold ztest test
  rw [InfAssocFromRowsTheory.int_matrix_cast_zero, matrix_eq_bot, FiniteMassSubmoduleSystem.rank_bot]

theorem one_layer (U : Presentation j) :
    ∃ L : List Probe, L.length = Fintype.card j ∧ ∀ C : ArithmeticGaussianGeometry,
      (amount C p U 1).toReal = (L.map (RankComparison.read C p)).sum := by
  obtain ⟨l, e, a⟩ := compress p U.out U.term
  refine ⟨l ++ List.replicate (Fintype.card j - l.length) blank, ?_, fun C => ?_⟩
  · rw [List.length_append, List.length_replicate, Nat.add_sub_of_le e]
  · rw [first, a, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      blank_zero, smul_zero, add_zero]

theorem layers (U : Presentation j) (n : ℕ) :
    ∃ L : List Probe, L.length = n * Fintype.card j ∧ ∀ C : ArithmeticGaussianGeometry,
      (amount C p U n).toReal = (L.map (RankComparison.read C p)).sum := by
  induction n generalizing U with
  | zero => exact ⟨[], by simp, by simp [zero]⟩
  | succ n ih =>
    obtain ⟨l, d, f⟩ := U.one_layer p
    obtain ⟨r, m, g⟩ := ih (U.divide p)
    refine ⟨l ++ r, by rw [List.length_append, d, m, Nat.succ_mul, add_comm], fun C => ?_⟩
    rw [next, ENNReal.toReal_add (finite _ _ _ _) (finite _ _ _ _), f, g,
      List.map_append, List.sum_append]

end Presentation

variable {x : Word i}

/-- No hypothesis on the complement of the covered carrier. -/
theorem Whole.layers (h : Whole x) (p : Nat.Primes) (w : ℕ) (b : x.width ≤ w) :
    ∃ L : List Probe, L.length = 2 * w * Fintype.card i ∧ ∀ A : ArithmeticGaussianGeometry,
      (L.map (RankComparison.read A p)).sum = x.height A p + w * (Fintype.card i : ℝ) := by
  obtain ⟨U, e⟩ := h.normalize p w b
  obtain ⟨l, d, a⟩ := U.layers p (2*w)
  refine ⟨l, d, fun A => ?_⟩
  let T := place A p
  have z : T.toLatticeSystem.logIndex (T.o.pow i) = 0 := sub_self _
  have g := ((x.strip A p).widen (b := (w : ℝ)) (by exact_mod_cast b)).1
  have y : T.scale (↑(2*w : ℕ)) (T.o.pow i) ≤ T.scale w (x.run A p) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, ClosedSubmoduleSystem.single_eq_mul _ _ h_ss_identity_mem]
    exact (monotone_in_proof w (T.scale_mem_C _ _ h_ss_identity_mem) (x.marked A p)).mpr g
  rw [← a, Presentation.amount, e, rel_identity_unit_translation
    (h_s_tendsto_mem _ (x.lat A p)) (h_s_tendsto_mem _ (T.pow_mem i)), sup_eq_left.mpr y,
    integral_identity_identity_range_gt_rel _ (x.lat A p),
    integral_identity_identity_range_gt_rel _ (T.pow_mem i), z, Word.height,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

end HeightTest
