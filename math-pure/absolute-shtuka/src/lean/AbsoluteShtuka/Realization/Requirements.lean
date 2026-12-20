module
public import ArithmeticFoundation.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import AbsoluteShtuka.Realization.EntropyLaw
public import AbsoluteShtuka.Realization.Universal

@[expose] public section


/- The data record carries no O, A or Frobenius assumptions. The types for
   filtered linear structures and scaled lattices supply the separate D and T laws. -/
noncomputable section
namespace AbsoluteShtuka.Realization.Spec
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open scoped ENNReal

structure Data where
  rational : Observations ℚ
  localSpace : Nat.Primes → ClosedSubmoduleSystem
  specialise : ∀ p : Nat.Primes, ∀ {ι} [Fintype ι],
    rational.space.Sub ι →o (localSpace p).Sub ι
  localAction : ∀ p, (localSpace p).Action Perm
  weight : ∀ p, rational.space.F → (localSpace p).X
  fibre : ∀ p : Nat.Primes, Observations (AlgebraicClosureZMod p)
  reduce : ∀ p {ι} [Fintype ι], rational.space.Sub ι →o (fibre p).space.Sub ι

def data (A : ArithmeticGaussianGeometry) : Data where
  rational := observe A.toGaussianGeometry
  localSpace p := (A.pl p).T
  specialise := A.realize
  localAction := A.localAct
  weight p := (A.pl p).realizeFiltration
  fibre p := observe (A.res p)
  reduce := A.red

abbrev rationalSystem (D : Data) := D.rational.space
def cuts (D : Data) (I : Sites) : Set ((rationalSystem D).Sub Unit) :=
  {U | ∃ x a, Good x ∧ x.IsFiltrationOn I ∧ U = (D.rational.cut x).step a}
def steps (D : Data) : Set ((rationalSystem D).Sub Unit) :=
  {U | ∃ x a, Good x ∧ U = (D.rational.cut x).step a}

structure Local (D : Data) (p : Nat.Primes) : Prop where
  typical : ∀ {ι} [Fintype ι] [DecidableEq ι], ∀ U ∈ (D.localSpace p).C ι, ∀ q : ℤ, q ≠ 0 →
    U.map (q • (1 : Matrix ι ι ℤ)) = (D.localSpace p).scale (padicValInt p q) U
  pure : ∀ {ι} [Fintype ι] (S : (rationalSystem D).Sub ι),
    (D.localSpace p).IsPure (D.specialise p S) ∧
    (D.localSpace p).localRank (D.specialise p S) = rank S
  sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : (rationalSystem D).Sub ι) (U : (rationalSystem D).Sub κ),
    D.specialise p (S.directSum U) = (D.specialise p S).directSum (D.specialise p U)
  pull : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : (rationalSystem D).Sub ι) (U : (rationalSystem D).Sub κ),
    D.specialise p (S ⊓ U.comap (intMatrixCast ℚ t)) =
      D.specialise p S ⊓ (D.specialise p U).comap t
  image : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : (rationalSystem D).Sub ι),
    (D.specialise p S).map t ≤ D.specialise p (S.map (intMatrixCast ℚ t))
  equivariant : ∀ g ι [Fintype ι] (S : (rationalSystem D).Sub ι), (D.localAction p).app g (D.specialise p S) =
    D.specialise p ((D.rational.permute.hom g).app ι S)
  extend : Continuous (D.weight p)
  finite : ∀ y, (Set.range y.step).Finite →
    IsLUB (Set.range fun a : ℝ => (D.localSpace p).scale (-a) (D.specialise p (y.step a)))
      (D.weight p y).pt.1

structure Reduction (D : Data) (p : Nat.Primes) : Prop where
  analytic : Laws (D.fibre p)
  dimension : ∀ {ι} [Fintype ι] (S : (rationalSystem D).Sub ι),
    rank (M:=(D.fibre p).space) (D.reduce p S) = rank S
  cut : ∀ x a, Good x → D.reduce p ((D.rational.cut x).step a) = ((D.fibre p).cut x).step a
  equivariant : ∀ g ι [Fintype ι] (S : (rationalSystem D).Sub ι),
    D.reduce p ((D.rational.permute.hom g).app ι S) = ((D.fibre p).permute.hom g).app ι (D.reduce p S)
  sum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : (rationalSystem D).Sub ι) (U : (rationalSystem D).Sub κ),
    D.reduce p (S.directSum U) = (D.reduce p S).directSum (D.reduce p U)
  defect : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : (rationalSystem D).Sub ι),
    (D.reduce p S).map (intMatrixCast (AlgebraicClosureZMod p) t) ≤ D.reduce p (S.map (intMatrixCast ℚ t)) ∧
    (D.fibre p).space.rel (D.reduce p (S.map (intMatrixCast ℚ t))) ((D.reduce p S).map (intMatrixCast _ t)) ≤
      (D.localSpace p).rel (D.specialise p (S.map (intMatrixCast ℚ t))) ((D.specialise p S).map t)

def GlobalBound (D : Data) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (U : ι → (rationalSystem D).Sub Unit)
    (v : Matrix ι (Fin m) ℤ) (S : ℕ → (rationalSystem D).Sub ι), (∀ j, U j ∈ steps D) →
    S 0 = BinaryForms.piSubspace U →
    (∀ i : Fin m, S (i+1) = S i ⊔ Sub.columnImage (fun j => (v j i : ℚ)) ⊤) →
    S m = ⊤ →
    ∃ w, TransportPlan v (fun j => rank (U j))
      (fun i => rank (S (i+1)) - rank (S i)) w ∧
    ∑' p : Nat.Primes, ENNReal.ofReal (Real.log p.val) * ∑ i : Fin m,
      (D.localSpace p).rel (D.specialise p (S (i+1))) (D.specialise p (S i) ⊔
          Sub.columnImage (fun j => v j i) (D.localSpace p).o) ≤
    ENNReal.ofReal (cost (fun j => rank (U j)) v w)

structure Axioms (D : Data) : Prop where
  A1 : Laws D.rational
  A2 : ∀ I J, Disjoint I J → ∀ {ι κ} [Fintype ι] [Fintype κ]
    (S : (rationalSystem D).Sub ι) (U : (rationalSystem D).Sub κ), SubmoduleSystem.GeneratedBy (cuts D I) ι S →
    SubmoduleSystem.GeneratedBy (cuts D J) κ U →
    rank (M:=rationalSystem D) (S.rectProd U) = rank S * rank U
  A3 : ∀ ι [Fintype ι] (S : (rationalSystem D).Sub ι), ∀ ε > 0, ∃ U, SubmoduleSystem.GeneratedBy (steps D) ι U ∧
    rank (M:=rationalSystem D) (S ⊔ U) - rank (M:=rationalSystem D) (S ⊓ U) < ε
  A4 : ∀ p, Local D p
  A5 : GlobalBound D
  A6 : ∀ p, Reduction D p
  frobenius : ∀ p {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : (rationalSystem D).Sub ι),
    rank (M:=(D.fibre p).space) ((D.reduce p S).map (t.map (fun a => a ^ p.val))) =
    rank (M:=(D.fibre p).space) ((D.reduce p S).map t)

theorem local_law (A : ArithmeticGaussianGeometry) (p : Nat.Primes) : Local (data A) p where
  typical := A.map_smul_eq_scale_padicValInt p
  pure := A.isPure_and_localRank_eq_rank p
  sum := A.realize_directSum p
  pull := A.realize_inf_comap p
  image := A.map_realize_le p
  equivariant := A.localAct_realize p
  extend := (A.pl p).continuous_realizeFiltration
  finite := by
    intro y hy
    have e := (A.pl p).isLUB_realizeFiltration y hy
    simp_rw [← A.realize_eq_pl p] at e
    exact e

theorem weight_unique (D : Data) (p : Nat.Primes) (h : Local D p)
    (f : (rationalSystem D).F → (D.localSpace p).X) (hf : Continuous f)
    (e : ∀ y : (rationalSystem D).F, (Set.range y.step).Finite →
      IsLUB (Set.range fun a : ℝ => (D.localSpace p).scale (-a) (D.specialise p (y.step a)))
        (f y).pt.1) : f = D.weight p := by
  apply hf.ext_on L2Filtration.dense_range_in_proof h.extend
  intro y hy
  exact L2Point.ext (Subtype.ext ((e y hy).unique (h.finite y hy)))

def realizedData : Data := data omegaPrime

theorem certified : Axioms realizedData where
  A1 := analytic omegaPrime.toGaussianGeometry
  A2 := omegaPrime.prod
  A3 := omegaPrime.dense
  A4 := local_law omegaPrime
  A5 := product_all omegaPrime
  A6 p := ⟨analytic (omegaPrime.res p),omegaPrime.rank_red p,omegaPrime.red_step_F p,
    omegaPrime.red_act p,omegaPrime.red_directSum p,omegaPrime.map_red_le_and_rel_le p⟩
  frobenius := omega_valid

#print axioms local_law
#print axioms weight_unique
#print axioms realizedData
#print axioms certified
end AbsoluteShtuka.Realization.Spec
