module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ArithmeticGaussianGeometry
public import UnaryHeights.Ranks.Gaussian

@[expose] public section

/-! An explicit obstruction to unique marked comparison, with all primes at once. -/
noncomputable section
namespace RankConstruction
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem
variable (A : ArithmeticGaussianGeometry)

def FixedRanks : Prop :=
  ∀ (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : A.M.Sub ι),
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map (t.map fun x => x ^ (p : ℕ))) =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map t)

def amplify : ArithmeticGaussianGeometry := { A with
  res := fun p => duplicate (A.res p)
  red := fun p {ι} _ =>
    ⟨fun S => (incl (A.res p).M).app ι (A.red p S),
      fun _ _ h => (incl (A.res p).M).mono ((A.red p).monotone h)⟩
  rank_red := fun p {_} _ S => (incl_dim _ _ _).trans (A.rank_red p S)
  red_step_F := fun p x a h => congrArg ((incl (A.res p).M).app Unit) (A.red_step_F p x a h)
  red_act := fun p g ι _ S =>
    (congrArg ((incl (A.res p).M).app ι) (A.red_act p g ι S)).trans
      (action_incl _ _ _ _).symm
  red_directSum := fun p {_ _} _ _ S T =>
    (congrArg ((incl (A.res p).M).app _) (A.red_directSum p S T)).trans
      ((incl (A.res p).M).app_direct_sum _ _)
  map_red_le_and_rel_le := by
    intro p ι κ _ _ t S
    let M := (A.res p).M
    let u := intMatrixCast (AlgebraicClosureZMod p) t
    let X := A.red p (S.map (intMatrixCast ℚ t))
    let Y := A.red p S
    change ((incl M).app ι Y).map u ≤ (incl M).app κ X ∧
      (twin M).rel ((incl M).app κ X) (((incl M).app ι Y).map u) ≤ _
    rw [← Hom.app_map, (incl_dim M).rel]
    exact ⟨(incl M).mono (A.map_red_le_and_rel_le p t S).1, (A.map_red_le_and_rel_le p t S).2⟩ }

theorem same_core : (amplify A).toGaussianGeometry = A.toGaussianGeometry ∧ (amplify A).pl = A.pl :=
  ⟨rfl, rfl⟩

theorem same_profile (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := ((amplify A).res p).M) (((amplify A).red p S).map t) =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map t) := by
  let M := (A.res p).M
  change FiniteMassSubmoduleSystem.rank (M := twin M) (((incl M).app ι (A.red p S)).map t) = _
  rw [← Hom.app_map, incl_dim M κ]

theorem amplify_frob (h : FixedRanks A) : FixedRanks (amplify A) := by
  intro p ι κ _ _ t S
  exact (same_profile A p _ S).trans ((h p t S).trans (same_profile A p t S).symm)

def HasSymmetry (p : Nat.Primes) : Prop :=
  let B := A.res p
  ∃ σ : B.M.toSubmoduleSystem.Hom B.M.toSubmoduleSystem,
    SubAppCondition (M := B.M) (N := B.M) σ ∧
    (∀ ι [Fintype ι] (U : B.M.Sub ι), σ.app ι (σ.app ι U) = U) ∧
    (∀ g ι [Fintype ι] (U : B.M.Sub ι),
      (B.act.hom g).app ι (σ.app ι U) = σ.app ι ((B.act.hom g).app ι U)) ∧
    (∀ ι [Fintype ι] (S : A.M.Sub ι), σ.app ι (A.red p S) = A.red p S) ∧
    (∀ x a, σ.app Unit ((B.F x).step a) = (B.F x).step a) ∧
    (∃ U : B.M.Sub Unit, σ.app Unit U ≠ U)

theorem symmetry (p : Nat.Primes) : HasSymmetry (amplify A) p := by
  let M := (A.res p).M
  exact ⟨swap M, swap_dim M, fun _ _ => swap_twice M,
    fun g _ _ => action_swap M (A.res p).act g,
    fun _ _ S => swap_incl M (A.red p S),
    fun x a => swap_incl M (((A.res p).F x).step a),
    moved M (A.res p).mass⟩

end RankConstruction
