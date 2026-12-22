module

public import UnaryHeights.Construction.Normalize
public import UnaryHeights.Construction.Descent
public import UnaryHeights.Construction.Generated
public import UnaryHeights.Ranks.Completion
public import UnaryHeights.Ranks.Product
public import UnaryHeights.Ranks.Integral

@[expose] public section

/- Product data are fixed before choosing any geometric fibre.
   Field names and local certificates follow the arithmetic proof framework. -/
noncomputable section
namespace GaussianModel
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem RankConstruction RankConstruction.Hull

def assemble (z : PowerInvariantGaussianModel) (d : ∀ p : Nat.Primes, z.LocalImpl p)
    (r : ∀ p : Nat.Primes, ResidueData z.massRep (d p).specializationData (AlgebraicClosureZMod p)) : ArithmeticGaussianGeometry where
  toGaussianGeometry := z.massRep
  prod := z.prod
  dense ι _ S := (z.gen ι).ge (Set.mem_univ S)
  pl p := place (p := p) (d p)
  B_pl_eq_univ _ := rfl
  map_smul_eq_scale_padicValInt p := (d p).subgroup_equiv_prod p.2
  realize p := (d p).specializationData.specialize
  realize_eq_pl _ _ := rfl
  isPure_and_localRank_eq_rank p := (d p).specializationData.pure
  realize_directSum p := (d p).specializationData.specialize_direct_sum
  realize_inf_comap p := (d p).specializationData.comap
  map_realize_le p := (d p).specializationData.map
  localAct p := (d p).act
  localAct_realize p g _ _ s := (d p).action_on_specialization p.2 g s
  primeDefectBound := z.matrix_le_enn_real d
  res p := (r p).res
  red p := (r p).red
  rank_red p := (r p).rank_reduction
  red_step_F p := (r p).reduce_step
  red_act p := (r p).reduce_action
  red_directSum p := (r p).reduce_direct_sum
  map_red_le_and_rel_le p := (r p).polynomial_identity_bound

def base : ArithmeticGaussianGeometry := assemble seed (chart seed) (fun p => geometric p (chart seed p))
def raw : ArithmeticGaussianGeometry := normalize base
theorem raw_frobenius : FixedRanks raw := fun p _ _ _ _ => prime_frobenius p (chart seed p)

def omega : ArithmeticGaussianGeometry := minimal raw
theorem frobenius : FixedRanks omega := minimal_frob raw raw_frobenius
theorem generated (p : Nat.Primes) : Generated omega p := dense raw p
theorem all_steps (p : Nat.Primes) (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    omega.red p ((omega.F x).step a) = ((omega.res p).F x).step a := by
  apply (iso_dim raw p).injective_algebra_map
  exact (lift_red raw p _).trans ((normalized_step base p x a).trans (step_eq raw p x a).symm)

theorem existence : ∃ A : ArithmeticGaussianGeometry, FixedRanks A ∧ ∀ p, Generated A p ∧ ¬HasSymmetry A p :=
  ⟨omega, frobenius, fun p => ⟨generated p, no_symmetry omega p (generated p)⟩⟩

end GaussianModel
