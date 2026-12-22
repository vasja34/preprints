module

public import UnaryHeights.Realization.Interval

@[expose] public section

noncomputable section
namespace IntegralRealization
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem
open RankConstruction RankConstruction.Hull GaussianModel
open scoped ENNReal

private theorem squeeze {a b c d : ℝ≥0∞} (ha : a ≤ c) (hb : b ≤ d)
    (h : c + d = a + b) (hf : a + b ≠ ∞) : a = c ∧ b = d := by
  have f := ENNReal.add_ne_top.mp hf
  constructor
  · refine le_antisymm ha (ENNReal.le_of_add_le_add_left f.2 ?_)
    rw [add_comm b c,add_comm b a,← h]
    exact add_le_add le_rfl hb
  · refine le_antisymm hb (ENNReal.le_of_add_le_add_left f.1 ?_)
    rw [← h]
    exact add_le_add ha le_rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : ArithmeticGaussianGeometry) (p : Nat.Primes)
  (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (Y : A.M.Sub κ)

theorem exact_pair [DecidableEq κ] (ht : S.map (intMatrixCast ℚ t) ≤ Y) :
    (A.res p).M.rel (A.red p Y) ((A.red p S).map (intMatrixCast _ t)) =
      (A.pl p).T.rel (A.realize p Y)
        (((A.realize p Y).map (pI p κ)) ⊔ (A.realize p S).map t) ∧
    (A.res p).M.rel ((A.red p S).map (intMatrixCast _ t)) ⊥ =
      (A.pl p).T.rel ((A.realize p S).map t) ((A.realize p Y).map (pI p κ)) := by
  classical
  have hred := (A.map_red_le_and_rel_le p t S).1.trans ((A.red p).monotone ht)
  have hr := (A.res p).M.rel_add bot_le hred
  have hsp := (A.map_realize_le p t S).trans ((A.realize p).monotone ht)
  have hy : (A.realize p Y).map (pI p κ) ≤ A.realize p Y := by
    rw [p_i_local]
    exact (A.pl p).T.scale_le _ zero_le_one _ (A.isPure_and_localRank_eq_rank p Y).1.1
  have hl := (A.pl p).T.rel_add le_sup_left (sup_le hy hsp)
  rw [length_one,hr,sup_comm _ ((A.realize p S).map t),RelAddEdistTheory.rel_identity,
    sup_comm ((A.realize p S).map t)] at hl
  apply squeeze (augmented A p t S Y ht) (kernel_bound A p t S Y ht) hl.symm
  rw [← hr,rel_eq_enn_real_lattice_system]
  exact ENNReal.ofReal_ne_top

-- The right hand side contains no residue object or reduction map.
def localRank : ℝ :=
  ((A.pl p).T.rel ((A.realize p S).map t)
    ((A.pl p).T.scale 1 (A.realize p (⊤ : A.M.Sub κ)))).toReal

theorem forced : ztest A p t S = localRank A p t S := by
  classical
  unfold ztest test rank localRank
  rw [(exact_pair A p t S ⊤ le_top).2,p_i_local]

theorem exact_loss :
    FiniteMassSubmoduleSystem.rank (M := A.M) (S.map (intMatrixCast ℚ t)) - ztest A p t S =
    ((A.pl p).T.rel (A.realize p (S.map (intMatrixCast ℚ t)))
      ((A.pl p).T.scale 1 (A.realize p (S.map (intMatrixCast ℚ t))) ⊔ (A.realize p S).map t)).toReal := by
  classical
  have e := (exact_pair A p t S (S.map (intMatrixCast ℚ t)) le_rfl).1
  have g := (A.map_red_le_and_rel_le p t S).1
  rw [p_i_local, rel_eq_enn_real_lattice_system, RealValuedLattice.rel,inf_eq_right.mpr g,sub_card_eq,sub_card_eq,A.rank_red] at e
  rw [← e,ENNReal.toReal_ofReal]
  · rfl
  have j := RealValuedLattice.strict_monotone_le g
  rw [sub_card_eq,sub_card_eq,A.rank_red] at j
  exact sub_nonneg.mpr j

theorem same_integer (r : System) (U : omega.M.Sub ι) :
    ztest (model r) p t U = ztest omega p t U :=
  (forced (model r) p t U).trans (forced omega p t U).symm

theorem automatic (r : System) (hf : FixedRanks (model r)) : Profile r p :=
  (projection_iff p r hf).mp fun _ _ _ _ _ U _ => same_integer p _ r U

theorem minimal_unique (r : System) (hf : FixedRanks (model r)) :
    Generated (model r) p ↔ ∃! f, Strict r p f :=
  ⟨fun h => (classify r p).mp ⟨h,automatic p r hf⟩, fun g => ((classify r p).mpr g).1⟩

end IntegralRealization
