module

public import AbsoluteShtuka.Realization.Measure

@[expose] public section

/- Adapted from the transport proofs in Gaussian.lean and Arithmetic.lean.
   The new coefficient space is the twisted two-sided stream, with all its
   distinguished spaces in the image of J. -/
noncomputable section
namespace AbsoluteShtuka.Realization
open AbsoluteShtuka.Ranks ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RadialMetricAction
variable (p : Nat.Primes)
abbrev forward : (specialFiber p).M.toSubmoduleSystem.Hom (lattice p).toSubmoduleSystem := send p
theorem aligned : SubAppCondition (M:=(specialFiber p).M) (N:=lattice p) (forward p) := send_dim p

def filtration (x : PartitionPath MixedAlphabetIndex) : (lattice p).F :=
  mapFiltration (forward p) (aligned p Unit) ((specialFiber p).F x)

theorem row_step (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    (filtration p x).step a = (forward p).app Unit (((specialFiber p).F x).step a) := rfl

theorem row_meet (x y : PartitionPath MixedAlphabetIndex) (a b : ℝ) :
    rank (M := lattice p) ((filtration p x).step a ⊓ (filtration p y).step b) =
    rank (M := (specialFiber p).M) (((specialFiber p).F x).step a ⊓ ((specialFiber p).F y).step b) := by
  rw [row_step, row_step, ← Hom.app_identity, aligned p Unit]

theorem rank_column_sum {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (AlgebraicClosureZMod p))
    (x : κ → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) :
    rank (M := lattice p) (⨆ i, Sub.columnImage (fun r => v r i) ((filtration p (x i)).step (a i))) =
    rank (M := (specialFiber p).M) (⨆ i, Sub.columnImage (fun r => v r i) (((specialFiber p).F (x i)).step (a i))) := by
  rw [← aligned p ρ (⨆ i, Sub.columnImage (fun r => v r i) (((specialFiber p).F (x i)).step (a i)))]
  simp only [← Finset.sup_univ_eq_iSup, Hom.app_eq_sup, Hom.app_column_image, row_step]

def geometry : GaussianGeometry (AlgebraicClosureZMod p) where
  M := lattice p
  mass := (aligned p).mass_eq.trans (specialFiber p).mass
  F := filtration p
  act := rotations p
  rank_act := invariant p
  act_step_eq_step_move g x a h := by
    exact (on_move p g _).trans (congrArg ((forward p).app Unit) ((specialFiber p).act_step_eq_step_move g x a h))
  chain := by
    intro I x y hx hy h u q r hp hq hr a b
    exact (row_meet p x y a b).trans ((specialFiber p).chain I x y hx hy h u q r hp hq hr a b)
  normal := by
    intro x y hx hy
    obtain ⟨u,q,r,h⟩ := (specialFiber p).normal x y hx hy
    exact ⟨u,q,r,fun a b => (row_meet p x y a b).trans (h a b)⟩
  scale t x ht hx := by
    unfold filtration
    rw [(specialFiber p).scale t x ht hx, FiniteMassSubmoduleSystem.map_filtration_smul]
  add I J x y hx hy h := by
    unfold filtration
    rw [(specialFiber p).add I J x y hx hy h, FiniteMassSubmoduleSystem.cone_identity]
  lift t I x hx := by
    unfold filtration
    rw [(specialFiber p).lift t I x hx, FiniteMassSubmoduleSystem.cone_identity, FiniteMassSubmoduleSystem.map_filtration_smul]
  dist_lift t I x y hx hy := by
    unfold filtration
    rw [(isometry_cone _ _).dist_eq, (isometry_cone _ _).dist_eq, (specialFiber p).dist_lift t I x y hx hy]
  power := by
    intro m c ρ κ _ _ v x a hx
    refine (rank_column_sum p v (fun i => c.pow (x i)) a).trans ?_
    exact ((specialFiber p).power c v x a hx).trans
      (rank_column_sum p v (fun i => PartitionPath.listSum (List.ofFn (x i))) a).symm

def omegaPrime : ArithmeticGaussianGeometry := { canon with
  res := fun p => geometry p
  red := fun p {ι} _ =>
    ⟨fun S => (forward p).app ι (canon.red p S),
      fun _ _ h => (forward p).mono ((canon.red p).monotone h)⟩
  rank_red := fun p {_} _ S => (aligned p _ _).trans (canon.rank_red p S)
  red_step_F := fun p x a h => congrArg ((forward p).app Unit) (canon.red_step_F p x a h)
  red_act := fun p g ι _ S =>
    (congrArg ((forward p).app ι) (canon.red_act p g ι S)).trans
      (on_move p g _).symm
  red_directSum := fun p {_ _} _ _ S T =>
    (congrArg ((forward p).app _) (canon.red_directSum p S T)).trans
      ((forward p).app_direct_sum _ _)
  map_red_le_and_rel_le := by
    intro p ι κ _ _ t S
    let u := intMatrixCast (AlgebraicClosureZMod p) t
    let X := canon.red p (S.map (intMatrixCast ℚ t))
    let Y := canon.red p S
    change ((forward p).app ι Y).map u ≤ (forward p).app κ X ∧
      (lattice p).rel ((forward p).app κ X) (((forward p).app ι Y).map u) ≤ _
    rw [← Hom.app_map, (aligned p).rel]
    exact ⟨(forward p).mono (canon.map_red_le_and_rel_le p t S).1, (canon.map_red_le_and_rel_le p t S).2⟩ }

theorem omega_profile (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : canon.M.Sub ι) :
    rank (M := (omegaPrime.res p).M) ((omegaPrime.red p S).map t) =
    rank (M := (canon.res p).M) ((canon.red p S).map t) := by
  change rank (M := lattice p) (((forward p).app ι (canon.red p S)).map t) = _
  rw [← Hom.app_map, aligned p κ]

theorem omega_valid : FixedRanks omegaPrime := by
  intro l ι κ _ _ t S
  exact (omega_profile l _ S).trans ((canon_rank l t S).trans (omega_profile l t S).symm)

#print axioms row_meet
#print axioms rank_column_sum
#print axioms geometry
#print axioms omegaPrime
#print axioms omega_profile
#print axioms omega_valid
end AbsoluteShtuka.Realization
