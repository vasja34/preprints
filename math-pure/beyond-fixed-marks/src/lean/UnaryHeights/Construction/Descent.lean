module

public import UnaryHeights.Construction.Seed
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntCastSurjectiveAct
public import ArithmeticFoundation.GaloisGaussianGeometry.BaseGeometryExistence.BaseChangeHom
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.MatrixLeENNReal

@[expose] public section

/- The local input is defined over the prime field. Carry the actual
   scalar extension all the way to the rank identity of the
   arithmetic proof framework. No pre-existing arithmetic object enters this construction. -/
noncomputable section
namespace GaussianModel
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem Arithmetic.AllDegreesForm

def chart (z : PowerInvariantGaussianModel) (p : Nat.Primes) : z.LocalImpl p :=
  Classical.choice (z.power_series_eq_mv_polynomial p.2)

def place {z : PowerInvariantGaussianModel} {p : Nat.Primes} (d : z.LocalImpl p) : GeometryPlace (z.M.Sub Unit) :=
  GeometryPlace.placeOfRealization d.R.T z.rep.mass d.specializationData.specialize
    (fun s => (d.specializationData.pure s).1) (fun s => (d.specializationData.pure s).2)

section Extension
variable {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : SpecializationData A.M T}
  {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
  (r : ResidueData A b k) {N : FiniteMassSubmoduleSystem.{0} L} (B : BaseChange r.res.M N)

def extend : ResidueData A b L :=
  let cov := B.sub_eq_app ⟨r.res.act, r.res.rank_act⟩
  let h := cov.choose_spec
  { res := (gaussian_action_transport r.res B (b := cov.choose) (fun g => h g Unit)).cardIdentity
    red := (baseChangeHomImpl B _).comp r.red
    rank_reduction s := (B.hSubGt _ (r.red s)).trans (r.rank_reduction s)
    reduce_step x a hx := congrArg (B.app Unit) (r.reduce_step x a hx)
    reduce_action g ι _ s := (congrArg (B.app ι) (r.reduce_action g ι s)).trans (h g ι _).symm
    reduce_direct_sum s t := (congrArg (B.app _) (r.reduce_direct_sum s t)).trans (B.app_direct_sum _ _)
    polynomial_identity_bound := by
      intro ι κ _ _ t s
      have map_eq := B.kroneckerMapApplyOneApplyEq (intMatrixCast k t) (r.red s)
      rw [algebra_map_int_matrix_cast] at map_eq
      have hred := r.polynomial_identity_bound t s
      refine ⟨map_eq.symm.trans_le ((baseChangeHomImpl B _).monotone hred.1), ?_⟩
      exact (congrArg (N.rel _) map_eq.symm).trans_le ((rel_app_eq B _ _).trans_le hred.2) }

theorem rank_extension [Fintype k] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι L) (s : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := (extend r B).res.M) (((extend r B).red s).map (t.map fun u => u ^ Fintype.card k)) =
    FiniteMassSubmoduleSystem.rank (M := (extend r B).res.M) (((extend r B).red s).map t) :=
  app_card B t (r.red s)
end Extension

section Prime
variable {z : PowerInvariantGaussianModel} (p : Nat.Primes) (d : z.LocalImpl p)
local instance : Fact (p : ℕ).Prime := ⟨p.2⟩

def primeModel : ResidueData z.massRep d.specializationData (ZMod p) := Classical.choice d.nonempty_residue_data_zmod

def change :=
  Classical.choice ((primeModel p d).res.M.exists_base_change (K' := AlgebraicClosure (ZMod p))).choose_spec

def geometric : ResidueData z.massRep d.specializationData (AlgebraicClosureZMod p) :=
  extend (primeModel p d) (change p d)

theorem prime_frobenius {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (s : z.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := (geometric p d).res.M) (((geometric p d).red s).map (t.map fun u => u ^ (p : ℕ))) =
    FiniteMassSubmoduleSystem.rank (M := (geometric p d).res.M) (((geometric p d).red s).map t) := by
  have h := rank_extension (primeModel p d) (change p d) t s
  rw [ZMod.card] at h
  exact h
end Prime

end GaussianModel
