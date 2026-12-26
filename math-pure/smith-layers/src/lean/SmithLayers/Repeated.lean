module

public import SmithLayers.TwoMarks

@[expose] public section

noncomputable section
namespace SmithLayers.Measure
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open AbsoluteShtuka.Laws
open scoped ENNReal

variable {D : Data} (h : Arithmetic D) (p : Nat.Primes) {B E I : Type}
  [Fintype B] [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq B]
  {G : Matrix E B ℤ} {q : B → ℤ}

theorem indicator {K : Type} [Field K] [DecidableEq K] (M : FiniteMassSubmoduleSystem.{0} K)
    (S : M.Sub I) (a : K) :
    toll M.toMeasuredSubmoduleSystem ⊤ S ⊥ a = if a = 0 then 0 else dim M S := by
  classical
  split
  · subst a
    rw [toll_zero, top_sup_eq, M.rel_eq_zero_of_le le_top]
  · exact toll_field _ _ _ _ ‹_›

theorem one_mass {K : Type} [Field K] (M : FiniteMassSubmoduleSystem.{0} K)
    (S : M.Sub I) (g : Presents G q) [DecidableEq K] :
    dim M ((copies B S).map (intMatrixCast K (amp I G))) =
      ∑ b, if (q b : K) = 0 then 0 else dim M S := by
  rw [cast_amp, dim, ← copies_bot, one_size _ _ _ (g.cast K)]
  exact Finset.sum_congr rfl fun _ _ => indicator _ _ _

include h

theorem one_balance (S : D.q.M.Sub I) (n : ℕ) (a : ℤ) :
    (↑(min n (padicValInt p.val a)) : ℝ≥0∞) * dim D.q.M S +
      toll (D.T p).toMeasuredSubmoduleSystem ⊤ (D.sp p S) (floorAt D p I n) a =
      n * (if (a : ℚ) = 0 then 0 else dim D.q.M S) := by
  by_cases e : a = 0
  · subst a
    rw [toll_zero, top_sup_eq, (D.T p).rel_eq_zero_of_le le_top]
    simp [padicValInt.zero]
  have aS := (h.places p).pure S
  rw [ite_eq_right (Int.cast_ne_zero.mpr e), toll, top_sup_eq, inf_top_eq,
    ← (D.T p).rel_inf, scalar_cut h p S a e,
    ← aS.2.2 _ (Nat.cast_nonneg _), (D.T p).rel_inf]
  erw [above h p S (n - padicValInt p.val a)]
  rw [add_comm, ← add_mul, ← Nat.cast_add, Nat.sub_add_min_cancel]

theorem repeated_cost (S : D.q.M.Sub I) (g : Presents G q) (n : ℕ) :
    cost D p n (amp I G) (copies B S) =
      (↑(∑ b, min n (padicValInt p.val (q b))) : ℝ≥0∞) * dim D.q.M S := by
  classical
  apply (ENNReal.add_left_inj (cost_finite h p (amp I G) (copies B S) n).2).mp
  rw [balance h, one_mass D.q.M S g, sp_copies h p, floors h p, one_size _ _ _ g,
    Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => (one_balance h p S n _).symm

theorem repeated_full (S : D.q.M.Sub I) (g : Presents G q) :
    full D p (amp I G) (copies B S) =
      (↑(∑ b, padicValInt p.val (q b)) : ℝ≥0∞) * dim D.q.M S := by
  rw [full_limit h]
  let r := ∑ b, padicValInt p.val (q b)
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup_of_le r ?_)
  · rw [repeated_cost h p S g]
    exact mul_le_mul_left (Nat.cast_le.mpr (Finset.sum_le_sum fun _ _ => min_le_right _ _)) _
  · rw [repeated_cost h p S g]
    have cut (b : B) : min r (padicValInt p.val (q b)) = padicValInt p.val (q b) :=
      min_eq_right (Finset.single_le_sum (f := fun c => padicValInt p.val (q c))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
    simp only [cut, le_refl]

omit h in
theorem residue_indicator (p : Nat.Primes) (a : ℤ) (s : ℝ≥0∞)
    [DecidableEq (AlgebraicClosureZMod p)] :
    (if 0 < padicValInt p.val a then s else 0) +
      (if (a : AlgebraicClosureZMod p) = 0 then 0 else s) =
      if (a : ℚ) = 0 then 0 else s := by
  by_cases e : a = 0
  · simp [e, padicValInt.zero]
  simp only [show (a : ℚ) ≠ 0 from Int.cast_ne_zero.mpr e, ↓reduceIte,
    CharP.intCast_eq_zero_iff (AlgebraicClosureZMod p) p.val a, Nat.pos_iff_ne_zero, ne_eq,
    padicValInt.eq_zero_iff, p.property.ne_one, e, false_or, not_not]
  split <;> simp_all

theorem repeated_gap (S : D.q.M.Sub I) (g : Presents G q) :
    gap D p (amp I G) (copies B S) =
      (Finset.univ.filter (fun b => 0 < padicValInt p.val (q b))).card * dim D.q.M S := by
  classical
  apply (ENNReal.add_left_inj (dim_finite (D.special p).M
    ((D.red p (copies B S)).map (intMatrixCast _ (amp I G))))).mp
  rw [gap_balance h, red_copies h, one_mass _ _ g, one_mass _ _ g, reduction_dim h,
    ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => (residue_indicator p _ _).symm

end SmithLayers.Measure
