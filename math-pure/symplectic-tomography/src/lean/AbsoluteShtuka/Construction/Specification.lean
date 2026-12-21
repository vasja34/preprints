module

public import AbsoluteShtuka.Construction.LocalLaws

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Laws
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open scoped ENNReal

-- Only linear spaces, filtrations, maps and the local scaled lattices are input data.
structure Data where
  q : FieldData ℚ
  T : Nat.Primes → ClosedSubmoduleSystem
  action : ∀ p, (T p).Action (renamingGroup MixedAlphabetIndex)
  sp : ∀ p, ∀ {ι} [Fintype ι], q.M.Sub ι →o (T p).Sub ι
  lift : ∀ p, q.M.F → (T p).toLatticeSystem.X
  special : ∀ p, FieldData (AlgebraicClosureZMod p)
  red : ∀ p, ∀ {ι} [Fintype ι], q.M.Sub ι →o (special p).M.Sub ι

def forget (A : ArithmeticGaussianGeometry) : Data where
  q := dataOf A.toGaussianGeometry
  T p := (A.pl p).T
  action := A.localAct
  sp := A.realize
  lift p := (A.pl p).realizeFiltration
  special p := dataOf (A.res p)
  red := A.red

def supportedCuts (B : FieldData ℚ) (I : Support) : Set (B.M.Sub Unit) :=
  {U | ∃ x a, On x I ∧ U = (B.F x).step a}

def Independent (B : FieldData ℚ) : Prop :=
  ∀ I J, Disjoint I J → ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (V : B.M.Sub κ),
    SubmoduleSystem.GeneratedBy (supportedCuts B I) ι S → SubmoduleSystem.GeneratedBy (supportedCuts B J) κ V →
    rank (M := B.M) (S.rectProd V) = rank S * rank V

def RationalDensity (B : FieldData ℚ) : Prop :=
  ∀ ι [Fintype ι] (S : B.M.Sub ι), ∀ ε > 0, ∃ V, SubmoduleSystem.GeneratedBy (cutsOf B) ι V ∧
    rank (M := B.M) (S ⊔ V) - rank (M := B.M) (S ⊓ V) < ε

structure Place (D : Data) (p : Nat.Primes) : Prop where
  lattice : Scaled (D.T p)
  typical : ∀ {ι} [Fintype ι] [DecidableEq ι], ∀ U ∈ (D.T p).C ι, ∀ a : ℤ, a ≠ 0 →
    U.map (a • (1 : Matrix ι ι ℤ)) = (D.T p).scale (padicValInt p.val a) U
  pure : ∀ {ι} [Fintype ι] (S : D.q.M.Sub ι), D.sp p S ∈ (D.T p).C ι ∧
    D.sp p S ≤ (D.T p).o.pow ι ∧ ∀ r, 0 ≤ r →
      D.sp p S ⊓ (D.T p).scale r ((D.T p).o.pow ι) = (D.T p).scale r (D.sp p S)
  rank : ∀ {ι} [Fintype ι] (S : D.q.M.Sub ι),
    ((D.T p).rel (D.sp p S) ((D.T p).scale 1 ((D.T p).o.pow ι))).toReal = rank S
  direct : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : D.q.M.Sub ι) (V : D.q.M.Sub κ),
    D.sp p (S.directSum V) = (D.sp p S).directSum (D.sp p V)
  pullback : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ) (S : D.q.M.Sub ι) (V : D.q.M.Sub κ),
    D.sp p (S ⊓ V.comap (intMatrixCast ℚ u)) = D.sp p S ⊓ (D.sp p V).comap u
  image : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ) (S : D.q.M.Sub ι),
    (D.sp p S).map u ≤ D.sp p (S.map (intMatrixCast ℚ u))
  move : ∀ g ι [Fintype ι] (S : D.q.M.Sub ι), (D.action p).app g (D.sp p S) =
    D.sp p ((D.q.act.hom g).app ι S)
  continuous : Continuous (D.lift p)
  least : ∀ y : D.q.M.F, (Set.range y.step).Finite →
    IsLUB (Set.range fun b : ℝ => (D.T p).scale (-b) (D.sp p (y.step b))) (D.lift p y).pt.1

structure Special (D : Data) (p : Nat.Primes) : Prop where
  dimension : Dimension (D.special p).M.toCompleteMeasuredSubmoduleSystem
  gaussian : Gaussian (D.special p)
  rank : ∀ {ι} [Fintype ι] (S : D.q.M.Sub ι),
    rank (M := (D.special p).M) (D.red p S) = rank S
  cuts : ∀ x a, Admissible x → D.red p ((D.q.F x).step a) = ((D.special p).F x).step a
  move : ∀ g ι [Fintype ι] (S : D.q.M.Sub ι), D.red p ((D.q.act.hom g).app ι S) =
    ((D.special p).act.hom g).app ι (D.red p S)
  direct : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : D.q.M.Sub ι) (V : D.q.M.Sub κ),
    D.red p (S.directSum V) = (D.red p S).directSum (D.red p V)
  defect : ∀ {ι κ} [Fintype ι] [Fintype κ] (u : Matrix κ ι ℤ) (S : D.q.M.Sub ι),
    (D.red p S).map (intMatrixCast _ u) ≤ D.red p (S.map (intMatrixCast ℚ u)) ∧
    (D.special p).M.rel (D.red p (S.map (intMatrixCast ℚ u))) ((D.red p S).map (intMatrixCast _ u)) ≤
      (D.T p).rel (D.sp p (S.map (intMatrixCast ℚ u))) ((D.sp p S).map u)

structure Arithmetic (D : Data) : Prop where
  dimension : Dimension D.q.M.toCompleteMeasuredSubmoduleSystem
  gaussian : Gaussian D.q
  independent : Independent D.q
  density : RationalDensity D.q
  places : ∀ p, Place D p
  product : ProductLaw D.q D.T D.sp
  reductions : ∀ p, Special D p

theorem check_laws (A : ArithmeticGaussianGeometry) : Arithmetic (forget A) where
  dimension := dimension _
  gaussian := gaussian_verified _
  independent := by
    have h (I : Support) :
        supportedCuts (dataOf A.toGaussianGeometry) I = stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I := by
      ext U
      exact ⟨fun ⟨x,a,hx,e⟩ => ⟨x,a,⟨I,(on_iff _ _).mp hx⟩,(on_iff _ _).mp hx,e⟩,
        fun ⟨x,a,_,hx,e⟩ => ⟨x,a,(on_iff _ _).mpr hx,e⟩⟩
    unfold Independent forget
    simp only [h]
    exact A.prod
  density := by
    have h : cutsOf (dataOf A.toGaussianGeometry) = A.toGaussianGeometry.stepSubspaces := by
      ext U
      simp only [cutsOf,eligible,GaussianGeometry.stepSubspaces,dataOf]
    unfold RationalDensity forget
    simp only [h]
    exact A.dense
  places p := by
    refine ⟨scaled _,A.map_smul_eq_scale_padicValInt p,fun S => (A.isPure_and_localRank_eq_rank p S).1,
      fun S => (A.isPure_and_localRank_eq_rank p S).2,A.realize_directSum p,A.realize_inf_comap p,A.map_realize_le p,A.localAct_realize p,
      (A.pl p).continuous_realizeFiltration,?_⟩
    intro y hy
    change A.M.F at y
    change IsLUB (Set.range fun b : ℝ => (A.pl p).T.scale (-b) (A.realize p (y.step b))) ((A.pl p).realizeFiltration y).pt.1
    simp only [A.realize_eq_pl]
    exact (A.pl p).isLUB_realizeFiltration y hy
  product := product_verified A
  reductions p := ⟨dimension _,gaussian_verified (A.res p),A.rank_red p,
    fun x a h => A.red_step_F p x a ((eligible _).mp h),A.red_act p,A.red_directSum p,A.map_red_le_and_rel_le p⟩

def object : Data := forget AbsoluteShtuka.Construction.omega
theorem exists_data : ∃ D : Data, Arithmetic D :=
  ⟨object,check_laws AbsoluteShtuka.Construction.omega⟩

#print axioms check_laws
#print axioms object
#print axioms exists_data
end AbsoluteShtuka.Laws
