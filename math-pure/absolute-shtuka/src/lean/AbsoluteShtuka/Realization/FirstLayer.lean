module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols
public import AbsoluteShtuka.Realization.Product
public import ArithmeticFoundation.ArakelovDegreeBounds.MapDegreeDefects.KerCongr

@[expose] public section


/- Recover the entire prime-field rank from the lattice using A6 twice. -/
noncomputable section
namespace AbsoluteShtuka.Realization
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.InfAssocFromRowsTheory Matrix
open scoped ENNReal

variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
local instance : Fact p.val.Prime := ⟨p.2⟩
local notation "k" => AlgebraicClosureZMod p

theorem sp_top : A.realize p (⊤ : A.M.Sub κ) = (A.pl p).T.o.pow κ :=
  (A.specializationData p).realize_top A.mass

theorem sp_bot : A.realize p (⊥ : A.M.Sub κ) = ⊥ :=
  (A.specializationData p).sub_eq_bot

abbrev disc [DecidableEq κ] (P : Nat.Primes) : Matrix κ κ ℤ :=
  (P.val : ℤ) • (1 : Matrix κ κ ℤ)

theorem disc_local [DecidableEq κ] :
    ((A.pl p).T.o.pow κ).map (disc p) = (A.pl p).T.scale 1 ((A.pl p).T.o.pow κ) := by
  rw [disc, A.map_smul_eq_scale_padicValInt p _ ClosedSubmoduleSystem.h_ss_identity_mem _ (Int.natCast_ne_zero.mpr p.2.ne_zero),
      padicValInt_self, Nat.cast_one]

omit [Fintype κ] in
theorem disc_field [DecidableEq κ] :
    intMatrixCast k (disc p : Matrix κ κ ℤ) = 0 := by
  rw [disc, AbsoluteShtuka.Ranks.scalar_cast, (CharP.intCast_eq_zero_iff k p.val _).mpr (dvd_refl _), zero_smul]

theorem disc_rat [DecidableEq κ] :
    (⊤ : A.M.Sub κ).map (intMatrixCast ℚ (disc p)) = ⊤ :=
  AbsoluteShtuka.Ranks.rational_image A _ _ (Int.natCast_ne_zero.mpr p.2.ne_zero)

def residueSize (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl p).T.rel ((A.realize p S).map t) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow κ))

def residueLoss (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl p).T.rel ((A.pl p).T.o.pow κ) ((A.pl p).T.scale 1 ((A.pl p).T.o.pow κ) ⊔ (A.realize p S).map t)

theorem balance (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    residueLoss A p t S + residueSize A p t S = ENNReal.ofReal (Fintype.card κ) := by
  have h : (A.pl p).T.scale 1 ((A.pl p).T.o.pow κ) ⊔ (A.realize p S).map t ≤ (A.pl p).T.o.pow κ :=
    sup_le ((A.pl p).T.scale_le 1 zero_le_one _ ClosedSubmoduleSystem.h_ss_identity_mem)
      ((A.map_realize_le p t S).trans (A.isPure_and_localRank_eq_rank p _).1.2.1)
  have e := (A.pl p).T.rel_add le_sup_left h
  rw [(A.pl p).T.rel_sup_left, SubalgebraIsFractionRingCondition.rel_scale_eq_card_mul zero_le_one, one_mul] at e
  exact e.symm

theorem lower (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.res p).M.rel ⊤ ((A.red p S).map (intMatrixCast k t)) ≤ residueLoss A p t S := by
  classical
  have h := (A.map_red_le_and_rel_le p (fromCols (disc p) t) ((⊤ : A.M.Sub κ).directSum S)).2
  rw [int_matrix_cast_from_cols, Sub.direct_sum_submodules_identity, disc_rat, top_sup_eq, A.red_eq_top,
      A.red_directSum, int_matrix_cast_from_cols, Sub.direct_sum_submodules_identity, disc_field, Sub.matrix_eq_bot, bot_sup_eq,
      sp_top, A.realize_directSum, sp_top, Sub.direct_sum_submodules_identity, disc_local] at h
  exact h

theorem upper (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.res p).M.rel ((A.red p S).map (intMatrixCast k t)) ⊥ ≤ residueSize A p t S := by
  classical
  let D := fromCols (disc p) t
  let q := fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ)
  let X := (⊤ : A.M.Sub κ).directSum S
  let H := X ⊓ Sub.comap (intMatrixCast ℚ D) (⊥ : A.M.Sub κ)
  have proj : H.map (intMatrixCast ℚ q) = S := by
    dsimp only [H,X,q,D]
    rw [int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one,MatrixDegreeCalculus.snd_direct_sum_inf_ker,disc_rat,Sub.comap_top_subspace,inf_top_eq]
  have localProj : (A.realize p H).map q =
      A.realize p S ⊓ Sub.comap t ((A.pl p).T.scale 1 ((A.pl p).T.o.pow κ)) := by
    dsimp only [H,X,q,D]
    rw [A.realize_inf_comap, sp_bot, A.realize_directSum, sp_top, MatrixDegreeCalculus.snd_direct_sum_inf_ker, disc_local]
  have inc : (A.red p H).map (intMatrixCast k q) ≤ (⊥ : (A.res p).M.Sub κ).comap (intMatrixCast k t) := by
    have e := Sub.mono_identity (intMatrixCast k q) (A.red_bound p D X (⊥ : A.M.Sub κ))
    dsimp only [X,q,D] at e
    rw [A.red_eq_bot,A.red_directSum,int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one,MatrixDegreeCalculus.snd_direct_sum_inf_ker,
      disc_field,Sub.matrix_eq_bot] at e
    dsimp only [H,X,q,D]
    rw [int_matrix_cast_from_cols,int_matrix_cast_from_cols,int_matrix_cast_zero,int_matrix_cast_one]
    exact e.trans inf_le_right
  have h := (A.map_red_le_and_rel_le p q H).2
  rw [proj,localProj,(A.pl p).T.rel_inf,← (A.pl p).T.rel_map_comap] at h
  rw [MeasuredSubmoduleSystem.rel_map_comap]
  exact ((A.res p).M.rel_bound _ inc).trans h

theorem exact_size (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.res p).M.rel ((A.red p S).map (intMatrixCast k t)) ⊥ = residueSize A p t S := by
  have total := (A.res p).M.rel_add (bot_le : ⊥ ≤ (A.red p S).map (intMatrixCast k t)) le_top
  have mass : (A.res p).M.rel (⊤ : (A.res p).M.Sub κ) ⊥ = ENNReal.ofReal (Fintype.card κ) := by
    rw [← ENNReal.ofReal_toReal (rel_distinct (M:=(A.res p).M) _ _), ← ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank, rank_top_eq_card_mul_mass,
      (A.res p).mass, mul_one]
  rw [mass, ← balance A p t S] at total
  have fin : residueLoss A p t S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_right le_rfl).trans_eq (balance A p t S))
  refine le_antisymm (upper A p t S) ((ENNReal.add_le_add_iff_left fin).mp ?_)
  rw [total]
  exact add_le_add_left (lower A p t S) _

theorem integer_rank (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    ArithmeticProofFramework.FiniteMassSubmoduleSystem.rank (M:=(A.res p).M) ((A.red p S).map (intMatrixCast k t)) = (A.pl p).T.localRank ((A.realize p S).map t) :=
  congrArg ENNReal.toReal (exact_size A p t S)

#print axioms balance
#print axioms lower
#print axioms upper
#print axioms exact_size
#print axioms integer_rank
end AbsoluteShtuka.Realization
