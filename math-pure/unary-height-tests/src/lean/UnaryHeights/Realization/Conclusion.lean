module

-- Stream realization adapted from the authors’ earlier vector construction.
public import UnaryHeights.Realization.Geometry

@[expose] public section

noncomputable section
namespace StreamModel
open RankConstruction RankConstruction.Hull ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem Arithmetic.AllDegreesForm
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

variable (p : Nat.Primes)
abbrev bundle (ι : Type) := (omegaPrime.res p).M.Sub ι

def transport (ι : Type) [Fintype ι] : Subspace p ι ≃o bundle p ι := toRows p ι

def Phi (ι : Type) [Fintype ι] : bundle p ι ≃o bundle p ι :=
  ((transport p ι).symm.trans (ordered p ι)).trans (transport p ι)

theorem transported {ι} [Fintype ι] (U : Subspace p ι) :
    Phi p ι (transport p ι U) = transport p ι (F p ι U) := by
  unfold Phi
  rw [OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.symm_apply_apply]
  rfl

theorem fixes_reductions {ι} [Fintype ι] (S : omegaPrime.M.Sub ι) :
    Phi p ι (omegaPrime.red p S) = omegaPrime.red p S := by
  change Phi p ι (transport p ι (canon.red p S)) = _
  exact (transported p _).trans (congrArg (transport p ι) (full_fixed p S))

theorem natural {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod p)) (X : bundle p ι) :
    Phi p κ (X.map t) = (Phi p ι X).map (t.map (sigma p)) := by
  obtain ⟨U,rfl⟩ := (transport p ι).surjective X
  have ap {i j} [Fintype i] [Fintype j] (s : Matrix j i (AlgebraicClosureZMod p)) (Y : Subspace p i) :
      (transport p i Y).map s = transport p j (Y.map s) := ((forward p).app_map _ _).symm
  rw [ap,transported,transported,full_matrix,ap]

theorem length {ι} [Fintype ι] (X Y : bundle p ι) :
    dist (Phi p ι X) (Phi p ι Y) = dist X Y := by
  obtain ⟨U,rfl⟩ := (transport p ι).surjective X
  obtain ⟨V,rfl⟩ := (transport p ι).surjective Y
  have e (u v : Subspace p ι) : dist (transport p ι u) (transport p ι v) = dist u v :=
    (aligned p).rank_distance_app _ _
  rw [transported,transported,e,e,(full_isometry p ι).dist_eq]

theorem implemented {ι} [Fintype ι] (X : bundle p ι) (z : ι → (omegaPrime.res p).M.W) :
    (fun i => operator canon p (z i)) ∈ (Phi p ι X).val ↔ z ∈ X.val := by
  obtain ⟨U,rfl⟩ := (transport p ι).surjective X
  rw [transported]
  exact full_vectors U z

theorem onto : Covers canon omegaPrime p := by
  refine ⟨forward p,⟨aligned p,fun _ _ S => ⟨S,rfl⟩,fun x a => ⟨x,a,rfl⟩,?_⟩,fun i _ => cover p i⟩
  exact fun g => ⟨g,fun _ _ U => (on_move p g U).symm⟩

theorem generated : Generated omegaPrime p := by
  obtain ⟨_,h,s⟩ := onto p
  exact transports h s (canon_dense p)

def VectorFrobenius (A : ArithmeticGaussianGeometry) (l : Nat.Primes) : Prop :=
  let V := (A.res l).M
  ∃ f : V.W → V.W, Function.Bijective f ∧
    (∀ x y, f (x+y) = f x + f y) ∧
    (∀ (a : AlgebraicClosureZMod l) x, f (a • x) = a ^ l.val • f x) ∧
    ∃ g : ∀ (ι : Type) [Fintype ι], V.Sub ι ≃o V.Sub ι,
      (∀ ι [Fintype ι], Isometry (g ι)) ∧
      (∀ ι [Fintype ι] (S : A.M.Sub ι), g ι (A.red l S) = A.red l S) ∧
      (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod l)) (U : V.Sub ι),
        g κ (U.map t) = (g ι U).map (t.map (fun a => a ^ l.val))) ∧
      (∀ ι [Fintype ι] (U : V.Sub ι) (z : ι → V.W),
        (fun i => f (z i)) ∈ (g ι U).val ↔ z ∈ U.val)

theorem lift_all : VectorFrobenius omegaPrime p := by
  obtain ⟨b,a,m⟩ := semilinear canon p
  exact ⟨operator canon p,b,a,m,Phi p,fun _ _ => Isometry.of_dist_eq (length p),
    fun _ _ => fixes_reductions p,fun _ _ _ _ => natural p, fun _ _ => implemented p⟩

theorem result :
    FixedRanks omegaPrime ∧ ∀ l : Nat.Primes, Generated omegaPrime l ∧
      VectorFrobenius omegaPrime l ∧ ¬ HasSymmetry omegaPrime l :=
  ⟨omega_valid,fun l => ⟨generated l, lift_all l, no_symmetry _ _ (generated l)⟩⟩

theorem exists_realized :
    ∃ A : ArithmeticGaussianGeometry, FixedRanks A ∧ ∀ l : Nat.Primes, Generated A l ∧ VectorFrobenius A l :=
  ⟨omegaPrime, omega_valid,fun l => ⟨generated l, lift_all l⟩⟩

end StreamModel
