module

public import UnaryHeights.Realization.Projection

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory Matrix
open scoped ENNReal
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def pI (p : Nat.Primes) (κ : Type) [DecidableEq κ] : Matrix κ κ ℤ :=
  (p.val : ℤ) • (1 : Matrix κ κ ℤ)

omit [Fintype κ] in
theorem p_i_zero [DecidableEq κ] :
    intMatrixCast (AlgebraicClosureZMod p) (pI p κ) = 0 := by
  rw [pI,RankConstruction.scalar_cast,Int.cast_natCast,CharP.cast_eq_zero (AlgebraicClosureZMod p) p.val,zero_smul]

theorem p_i_id [DecidableEq κ] (Y : A.M.Sub κ) :
    Y.map (intMatrixCast ℚ (pI p κ)) = Y :=
  RankConstruction.rational_image A _ Y (by exact_mod_cast p.2.ne_zero)

theorem p_i_local [DecidableEq κ] (Y : A.M.Sub κ) :
    (A.realize p Y).map (pI p κ) = (A.pl p).T.scale 1 (A.realize p Y) := by
  rw [pI,A.map_smul_eq_scale_padicValInt p _ (A.isPure_and_localRank_eq_rank p Y).1.1 _ (by exact_mod_cast p.2.ne_zero),
    padicValInt.self p.2.one_lt, Nat.cast_one]

theorem length_one [DecidableEq κ] (Y : A.M.Sub κ) :
    (A.pl p).T.rel (A.realize p Y) ((A.realize p Y).map (pI p κ)) =
      (A.res p).M.rel (A.red p Y) ⊥ := by
  rw [p_i_local, (A.isPure_and_localRank_eq_rank p Y).1.rel_eq_enn_real zero_le_one, one_mul, (A.isPure_and_localRank_eq_rank p Y).2,
    rel_eq_enn_real_lattice_system, RealValuedLattice.rel, inf_bot_eq, sub_card_eq, sub_card_eq, FiniteMassSubmoduleSystem.rank_bot, sub_zero, A.rank_red]

variable (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (Y : A.M.Sub κ)
  (ht : S.map (intMatrixCast ℚ t) ≤ Y)

include ht in
theorem augmented [DecidableEq κ] :
    (A.res p).M.rel (A.red p Y) ((A.red p S).map (intMatrixCast _ t)) ≤
    (A.pl p).T.rel (A.realize p Y)
      (((A.realize p Y).map (pI p κ)) ⊔ (A.realize p S).map t) := by
  have h := (A.map_red_le_and_rel_le p (fromCols (pI p κ) t) (Y.directSum S)).2
  rw [int_matrix_cast_from_cols,direct_sum_submodules_identity,p_i_id,sup_eq_left.mpr ht,A.red_directSum,int_matrix_cast_from_cols,direct_sum_submodules_identity,
    p_i_zero,matrix_eq_bot,bot_sup_eq,A.realize_directSum,direct_sum_submodules_identity] at h
  exact h

-- Project the solution space p y + t x = 0 to x. Over Q its image is S.
include ht in
theorem kernel_bound [DecidableEq κ] [DecidableEq ι] :
    (A.res p).M.rel ((A.red p S).map (intMatrixCast _ t)) ⊥ ≤
      (A.pl p).T.rel ((A.realize p S).map t) ((A.realize p Y).map (pI p κ)) := by
  let a := fromCols (pI p κ) t
  let D : A.M.Sub (κ ⊕ ι) := Y.directSum S
  let K := D ⊓ Sub.comap (intMatrixCast ℚ a) ⊥
  have image : K.map (intMatrixCast ℚ (sndZ κ ι)) = S := by
    unfold K D a sndZ
    rw [int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one,MatrixDegreeCalculus.snd_direct_sum_inf_ker,p_i_id,inf_eq_left]
    exact comap_submodule_iff_s_identity.mp ht
  have e := (A.map_red_le_and_rel_le p (sndZ κ ι) K).2
  rw [image] at e
  have g := mono_identity (intMatrixCast (AlgebraicClosureZMod p) (sndZ κ ι)) (A.red_bound p a D ⊥)
  change (A.red p K).map _ ≤ _ at g
  unfold a D sndZ at g
  rw [A.red_directSum,A.red_eq_bot,int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one,
    MatrixDegreeCalculus.snd_direct_sum_inf_ker,p_i_zero,matrix_eq_bot] at g
  have hlocal : (A.realize p K).map (sndZ κ ι) =
      A.realize p S ⊓ Sub.comap t ((A.realize p Y).map (pI p κ)) := by
    unfold K D a sndZ
    rw [A.realize_inf_comap,A.sub_eq_bot,A.realize_directSum,MatrixDegreeCalculus.snd_direct_sum_inf_ker]
  rw [hlocal,(A.pl p).T.rel_inf,← RelAddEdistTheory.rel_map_comap,sndZ,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one] at e
  rw [RelAddEdistTheory.rel_map_comap]
  exact (RelAddEdistTheory.rel_bound _ _ (g.trans inf_le_right)).trans e

end IntegralRealization
