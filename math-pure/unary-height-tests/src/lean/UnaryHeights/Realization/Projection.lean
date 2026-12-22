module

public import UnaryHeights.Realization.Descent

@[expose] public section

noncomputable section
namespace IntegralRealization
open GaussianModel RankConstruction.Hull
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.BasisTensorProductTheory
open ArithmeticProofFramework.RealValuedLattice ArithmeticProofFramework.InfAssocFromRowsTheory Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

theorem split_image [DecidableEq ι] {u : Matrix κ ι ℤ} {v : Matrix ι κ ℤ}
    (h : v * u = 1) (S : A.M.Sub ι) :
    A.red p (S.map (intMatrixCast ℚ u)) = (A.red p S).map (intMatrixCast _ u) := by
  have hi (K : Type) [Field K] : intMatrixCast K v * intMatrixCast K u = 1 := by
    rw [← mul_identity_from_rows_from_cols, h, int_matrix_cast_one]
  symm
  refine eq_of_le_of_rank_ge (M := (A.res p).M) (A.map_red_le_and_rel_le p u S).1 ?_
  rw [A.rank_red, rank_map_of_left_inverse (hi ℚ), rank_map_of_left_inverse (hi (AlgebraicClosureZMod p)), A.rank_red]

def sndZ (ι κ : Type) [DecidableEq κ] : Matrix κ (ι ⊕ κ) ℤ := fromCols 0 1

theorem graph_test [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    ztest A p (sndZ ι κ) (S.map (intMatrixCast ℚ (fromRows (1 : Matrix ι ι ℤ) t))) = ztest A p t S := by
  have fst : (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) * fromRows (1 : Matrix ι ι ℤ) t = 1 := by
    rw [fromCols_mul_fromRows,Matrix.one_mul,Matrix.zero_mul,add_zero]
  have snd : sndZ ι κ * fromRows (1 : Matrix ι ι ℤ) t = t := by
    rw [sndZ,fromCols_mul_fromRows,Matrix.zero_mul,Matrix.one_mul,zero_add]
  unfold ztest test
  rw [split_image A p fst, h_identity, ← mul_identity_from_rows_from_cols, snd]

theorem stable (t : Matrix κ ι (AlgebraicClosureZMod p)) (S T : A.M.Sub ι) :
    |test A p t S - test A p t T| ≤ rankDistance S T :=
  (sub_bound _ _).trans ((rank_distance_image_le (M := (A.res p).M) t _ _).trans
    (rank_distance_map_le (A.red p).monotone (A.rank_red p) S T))

variable (r : System)
def Projections : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : omega.M.Sub (ι ⊕ κ)), omega.toGaussianGeometry.IsStepGenerated S →
    ztest (model r) p (sndZ ι κ) S = ztest omega p (sndZ ι κ) S

theorem integers (h : Projections p r) (u : Matrix κ ι ℤ) (S : omega.M.Sub ι) :
    ztest (model r) p u S = ztest omega p u S := by
  classical
  by_contra ne
  have e := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨T, ht, d⟩ := omega.dense ι S _ (half_pos e)
  have g := h ι κ (T.map (intMatrixCast ℚ (fromRows 1 u))) (SubmoduleSystem.GeneratedBy.map _ ht)
  erw [graph_test (model r) p u T, graph_test omega p u T] at g
  have f (B : ArithmeticGaussianGeometry) (S T : B.M.Sub ι) :
      |ztest B p u S - ztest B p u T| ≤ rankDistance S T := stable B p _ S T
  have i : |ztest (model r) p u S - ztest (model r) p u T| ≤ rankDistance S T := f (model r) S T
  have j := f omega S T
  rw [g] at i
  linarith [abs_sub_le (ztest (model r) p u S) (ztest omega p u T) (ztest omega p u S),
    abs_sub_comm (ztest omega p u S) (ztest omega p u T)]

theorem projection_iff (hf : RankConstruction.FixedRanks (model r)) : Projections p r ↔ Profile r p := by
  constructor
  · intro h ι κ _ _ t S
    obtain ⟨d,hd,u,k⟩ := descend p t
    apply mul_left_cancel₀ (show (d : ℝ) ≠ 0 by positivity)
    exact (k (model r) hf S).symm.trans ((integers p r h u _).trans (k omega frobenius S))
  · intro h ι κ _ _ _ S _
    exact h _ S

theorem classify_projections (hf : RankConstruction.FixedRanks (model r)) :
    Generated (model r) p ∧ Projections p r ↔ ∃! f, Strict r p f := by
  rw [projection_iff p r hf, classify]

end IntegralRealization
