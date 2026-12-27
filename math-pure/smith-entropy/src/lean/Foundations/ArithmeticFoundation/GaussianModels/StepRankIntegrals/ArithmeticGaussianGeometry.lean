-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.GeometryPlace
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SpecializationData
public import ArithmeticFoundation.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
import ArithmeticFoundation.GaussianModels.StepRankIntegrals.LubDir

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

abbrev AlgebraicClosureZMod (P : Nat.Primes) : Type := @AlgebraicClosure (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Field (AlgebraicClosureZMod P) :=
  @AlgebraicClosure.instField (ZMod P.1) (@ZMod.instField P.1 ⟨P.2⟩)
instance (P : Nat.Primes) : Infinite (AlgebraicClosureZMod P) := IsAlgClosed.instInfinite
instance (P : Nat.Primes) : CharP (AlgebraicClosureZMod P) P.1 :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  (inferInstance : CharP (AlgebraicClosure (ZMod P.1)) P.1)

structure ArithmeticGaussianGeometry extends GaussianGeometry ℚ where
  prod : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration F
  dense : ∀ ι [Fintype ι] (S : M.Sub ι), ∀ ε > 0, ∃ S', toGaussianGeometry.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε
  pl : Nat.Primes → GeometryPlace (M.Sub Unit)
  B_pl_eq_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  map_smul_eq_scale_padicValInt : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SubmoduleSystem.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale (padicValInt ℓ q) S
  realize : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSubmoduleSystem.Sub ι
  realize_eq_pl : ∀ ℓ S, realize ℓ S = (pl ℓ).realize S
  isPure_and_localRank_eq_rank : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.IsPure (realize ℓ S) ∧ (pl ℓ).T.localRank (realize ℓ S) = FiniteMassSubmoduleSystem.rank S
  realize_directSum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    realize ℓ (S.directSum S' : M.Sub (ι ⊕ κ)) = (realize ℓ S).directSum (realize ℓ S')
  realize_inf_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    realize ℓ (S ⊓ S'.comap (intMatrixCast ℚ t)) = realize ℓ S ⊓ (realize ℓ S').comap t
  map_realize_le : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (realize ℓ S).map t ≤ realize ℓ (S.map (intMatrixCast ℚ t))
  localAct : ∀ ℓ, (pl ℓ).T.Action (renamingGroup MixedAlphabetIndex)
  localAct_realize : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (localAct ℓ).app g (realize ℓ S) = realize ℓ ((act.hom g).app ι S)
  primeDefectBound : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → M.Sub Unit) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ), (∀ j, U j ∈ toGaussianGeometry.stepSubspaces) → S 0 = BinaryForms.piSubspace U →
    (∀ i : Fin n, S (i + 1) = S i ⊔ SubmoduleSystem.Sub.columnImage (fun j => (v j i : ℚ)) ⊤) → S n = ⊤ →
    ∃ w, IsRowAllocation (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => FiniteMassSubmoduleSystem.rank (U j)) fun i : Fin n => FiniteMassSubmoduleSystem.rank (S (i + 1)) - FiniteMassSubmoduleSystem.rank (S i)) w ∧
      ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * ∑ i : Fin n, (pl ℓ).T.rel (realize ℓ (S (i + 1)))
        (realize ℓ (S i) ⊔ SubmoduleSystem.Sub.columnImage (fun j => v j i) (pl ℓ).T.o) ≤
      ENNReal.ofReal (logWeightPlusEntropy (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w)
  res : ∀ P : Nat.Primes, GaussianGeometry (AlgebraicClosureZMod P)
  red : ∀ P {ι : Type} [Fintype ι], M.Sub ι →o (res P).M.Sub ι
  rank_red : ∀ P {ι} [Fintype ι] (S : M.Sub ι), FiniteMassSubmoduleSystem.rank (M := (res P).M) (red P S) = FiniteMassSubmoduleSystem.rank S
  red_step_F : ∀ P (x : PartitionPath MixedAlphabetIndex) a, x.IsFinitelySupportedFiltration → red P ((F x).step a) = ((res P).F x).step a
  red_act : ∀ P g ι [Fintype ι] (S : M.Sub ι),
    red P ((act.hom g).app ι S) = ((res P).act.hom g).app ι (red P S)
  red_directSum : ∀ P {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red P (S.directSum S' : M.Sub (ι ⊕ κ)) = (red P S).directSum (red P S')
  map_red_le_and_rel_le : ∀ P {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (red P S).map (intMatrixCast _ t) ≤ red P (S.map (intMatrixCast ℚ t)) ∧
    (res P).M.rel (red P (S.map (intMatrixCast ℚ t))) ((red P S).map (intMatrixCast _ t)) ≤
      (pl P).T.rel (realize P (S.map (intMatrixCast ℚ t))) ((realize P S).map t)

namespace ArithmeticGaussianGeometry
variable (A : ArithmeticGaussianGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
def localImageDefect (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.realize ℓ (S.map (intMatrixCast ℚ t))) ((A.realize ℓ S).map t)).toReal
def globalImageDefect (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.localImageDefect ℓ t S
theorem red_eq_top_arithmetic_gaussian_geometry (P : Nat.Primes) : A.red P (⊤ : A.M.Sub Unit) = ⊤ :=
  CompleteRankLattice.a_eq_top (L := (A.res P).M.Sub Unit) (((A.rank_red P ⊤).trans A.mass).trans (A.res P).mass.symm).ge
def reduceFiltration (P : Nat.Primes) (y : A.M.F) : (A.res P).M.F :=
  L2Filtration.mapRankPreserving (L' := (A.res P).M.Sub Unit) (A.red P) (A.rank_red P) (A.red_eq_top_arithmetic_gaussian_geometry P) y
def IsFiniteStepGenerated (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.toGaussianGeometry.IsStepGenerated (y.step a)
abbrev X (ℓ : Nat.Primes) := (A.pl ℓ).T.toLatticeSystem.X
instance (ℓ : Nat.Primes) : MulAction (renamingGroup MixedAlphabetIndex) (A.X ℓ) := (A.localAct ℓ).mulActionInProof
instance (ℓ : Nat.Primes) : IsIsometricSMul (renamingGroup MixedAlphabetIndex) (A.X ℓ) := ⟨(A.localAct ℓ).isometry_in_proof_closed_submodule_system_action⟩
theorem integral_identity_identity_arithmetic_gaussian_geometry (ℓ) (g : renamingGroup MixedAlphabetIndex) (n : A.X ℓ) :
    (A.pl ℓ).integralIdentity (g • n) = (A.pl ℓ).integralIdentity n ∧ g • (L2Point.o : A.X ℓ) = L2Point.o :=
  ⟨(A.localAct ℓ).integral_identity g n.pt.2, (A.localAct ℓ).base_identity_mul_action_eq g⟩
theorem subgroup_equiv_prod (ℓ : Nat.Primes) : (A.pl ℓ).T.SubmoduleSystemSubCondition ℓ := A.map_smul_eq_scale_padicValInt ℓ
theorem value_eq_zero_arithmetic_gaussian_geometry (y : A.M.F) (h : ∀ g : renamingGroup MixedAlphabetIndex, A.toGaussianGeometry.actFiltration g y = y) : y.shiftByNegFirstMoment = 0 :=
  A.toGaussianGeometry.value_eq_zero_arithmetic_gaussian_geometry A.prod (A.dense Unit) y h
def specializationData (ℓ : Nat.Primes) : SpecializationData A.M (A.pl ℓ).T :=
  ⟨A.realize ℓ, A.isPure_and_localRank_eq_rank ℓ, A.realize_directSum ℓ, A.realize_inf_comap ℓ, A.map_realize_le ℓ⟩
theorem reduction_filtration (P : Nat.Primes) {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : A.reduceFiltration P (A.F x) = (A.res P).F x :=
  L2Filtration.ext (funext fun a => A.red_step_F P x a h)
private theorem hy_range_eq (ℓ) (g : renamingGroup MixedAlphabetIndex) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).realizeFiltration (A.toGaussianGeometry.actFiltration g y) = (A.localAct ℓ).shiftBoundSubtype g ((A.pl ℓ).realizeFiltration y) := by
  have hy' : (Set.range (A.toGaussianGeometry.actFiltration g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).realize S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine L2Point.ext (Subtype.ext ((A.localAct ℓ).app_identity_lub_dir g (fun β => (A.pl ℓ).T.scale_mem_C _ _ (hC _))
    ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration y).pt.2) ((A.pl ℓ).T.L_le_C _ ((A.pl ℓ).realizeFiltration _).pt.2) ((A.pl ℓ).isLUB_realizeFiltration y hy) ?_))
  simp only [(A.localAct ℓ).scale g _ _ (hC _)]
  simpa only [← A.realize_eq_pl, A.localAct_realize, GaussianGeometry.step_eq_act] using (A.pl ℓ).isLUB_realizeFiltration _ hy'
theorem place_eq (ℓ) (g : renamingGroup MixedAlphabetIndex) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).isUnitIffEval (A.toGaussianGeometry.actFiltration g y) = g • (A.pl ℓ).isUnitIffEval y ∧
    (A.pl ℓ).b (A.toGaussianGeometry.actFiltration g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).continuous_place_eq _ ((A.localAct ℓ).isometry_in_proof_closed_submodule_system_action g) (A.toGaussianGeometry.actFiltration g)
    (A.toGaussianGeometry.isometry_in_proof_gaussian_geometry g).continuous (A.toGaussianGeometry.subgroup_equiv_nat_abs_eq g)
    (fun y => by rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, A.toGaussianGeometry.subgroup_equiv_matrix_eq, A.toGaussianGeometry.nat_abs_identity_gaussian_geometry])
    fun _ hy => A.hy_range_eq ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
end ArithmeticGaussianGeometry

end ArithmeticProofFramework
