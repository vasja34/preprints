module

-- Generation lemmas for the comparison of realizations.
public import AbsoluteShtuka.Construction.Generation
public import AbsoluteShtuka.Realization.RankTests

@[expose] public section

noncomputable section
namespace AbsoluteShtuka.Ranks.Hull
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

theorem no_symmetry (denseA : Generated A p) : ¬ HasSymmetry A p := by
  rintro ⟨σ, hσ, _, move, red, cutFix, x, hx⟩
  have fixed : ∀ {ι} [Fintype ι] {U : (A.res p).M.Sub ι}, Made A p U → σ.app ι U = U := by
    intro ι _ U h
    induction h with
    | red S => exact red _ S
    | step y b => exact cutFix y b
    | zero => exact σ.app_eq_bot
    | meet _ _ e d => rw [Hom.app_identity, e, d]
    | join _ _ e d => rw [Hom.app_sup, e, d]
    | image t _ e => rw [Hom.app_map, e]
    | pre t _ e => rw [Hom.app_comap, e]
    | move g _ e => rw [← move, e]
  let D := rankDistance (L := (A.res p).M.Sub Unit)
  have pos : 0 < D x (σ.app Unit x) :=
    lt_of_le_of_ne (rank_distance_nonneg _ _) fun e => hx (eq_of_rel_add_rel_eq_zero e.symm).symm
  obtain ⟨y,hy,dy⟩ := denseA Unit x _ (half_pos pos)
  have m := hσ.rank_distance_app x y
  rw [fixed hy, sup_comm_inf_comm_eq] at m
  have t := rel_triangle (L := (A.res p).M.Sub Unit) x y (σ.app Unit x)
  rw [m] at t
  exact (not_lt_of_ge t) (by rw [← two_mul]; exact (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp dy)

end AbsoluteShtuka.Ranks.Hull
namespace AbsoluteShtuka.Ranks.Hull
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes}

abbrev Arrow (C D : ArithmeticGaussianGeometry) (l : Nat.Primes) :=
  (C.res l).M.toSubmoduleSystem.Hom (D.res l).M.toSubmoduleSystem

-- Relabelling is allowed. It need not be invertible on labels.
structure Preserves (C D : ArithmeticGaussianGeometry) (l : Nat.Primes) (f : Arrow C D l) : Prop where
  dim : SubAppCondition (M := (C.res l).M) (N := (D.res l).M) f
  red : ∀ ι [Fintype ι] (S : C.M.Sub ι), ∃ T : D.M.Sub ι, f.app ι (C.red l S) = D.red l T
  cut : ∀ x a, ∃ y b, f.app Unit (((C.res l).F x).step a) = ((D.res l).F y).step b
  move : ∀ g, ∃ h, ∀ ι [Fintype ι] (U : (C.res l).M.Sub ι),
    f.app ι (((C.res l).act.hom g).app ι U) = ((D.res l).act.hom h).app ι (f.app ι U)

theorem maps_terms {f : Arrow A B p} (hf : Preserves A B p f)
    {ι} [Fintype ι] {U : (A.res p).M.Sub ι} (h : Made A p U) : Made B p (f.app ι U) := by
  induction h with
  | red S =>
    obtain ⟨T,e⟩ := hf.red _ S
    rw [e]
    exact .red T
  | step x a =>
    obtain ⟨y,b,e⟩ := hf.cut x a
    rw [e]
    exact .step y b
  | zero i => rw [Hom.app_eq_bot]; exact .zero i
  | meet _ _ i j => rw [Hom.app_identity]; exact .meet i j
  | join _ _ i j => rw [Hom.app_sup]; exact .join i j
  | image t _ i => rw [Hom.app_map]; exact .image t i
  | pre t _ i => rw [Hom.app_comap]; exact .pre t i
  | move g _ i =>
    obtain ⟨k,e⟩ := hf.move g
    rw [e]
    exact .move k i

theorem transports {f : Arrow A B p} (hf : Preserves A B p f)
    (onto : ∀ ι [Fintype ι], Function.Surjective (f.app ι))
    (h : Generated A p) : Generated B p := by
  intro ι _ Y ε he
  obtain ⟨X,rfl⟩ := onto ι Y
  obtain ⟨U,hU,d⟩ := h ι X ε he
  exact ⟨f.app ι U, maps_terms hf hU, (hf.dim.rank_distance_app _ _).trans_lt d⟩

theorem unique_map (h : Generated A p) (f g : Arrow A B p)
    (hf : SubAppCondition (M := (A.res p).M) (N := (B.res p).M) f)
    (hg : SubAppCondition (M := (A.res p).M) (N := (B.res p).M) g)
    (red : ∀ ι [Fintype ι] S, f.app ι (A.red p S) = g.app ι (A.red p S))
    (cuts : ∀ x a, f.app Unit (((A.res p).F x).step a) = g.app Unit (((A.res p).F x).step a))
    (comm : ∀ u ι [Fintype ι] (U : (A.res p).M.Sub ι), f.app ι U = g.app ι U →
      f.app ι (((A.res p).act.hom u).app ι U) = g.app ι (((A.res p).act.hom u).app ι U)) :
    f = g := by
  have fixed : ∀ {ι} [Fintype ι] {U : (A.res p).M.Sub ι}, Made A p U → f.app ι U = g.app ι U := by
    intro ι _ U hu
    induction hu with
    | red S => exact red _ S
    | step x a => exact cuts x a
    | zero => rw [Hom.app_eq_bot, Hom.app_eq_bot]
    | meet _ _ e d => rw [Hom.app_identity, Hom.app_identity, e, d]
    | join _ _ e d => rw [Hom.app_sup, Hom.app_sup, e, d]
    | image t _ e => rw [Hom.app_map, Hom.app_map, e]
    | pre t _ e => rw [Hom.app_comap, Hom.app_comap, e]
    | move u _ e => exact comm u _ _ e
  refine Hom.ext fun ι _ x => ?_
  apply eq_of_rel_add_rel_eq_zero (L := (B.res p).M.Sub ι)
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (rank_distance_nonneg ..)
  obtain ⟨y,hy,d⟩ := h ι x _ (half_pos he)
  have t := rel_triangle (L := (B.res p).M.Sub ι) (f.app ι x) (f.app ι y) (g.app ι x)
  rw [hf.rank_distance_app, fixed hy, hg.rank_distance_app, sup_comm_inf_comm_eq y] at t
  linarith

def Covers (C D : ArithmeticGaussianGeometry) (l : Nat.Primes) : Prop :=
  ∃ f : Arrow C D l, Preserves C D l f ∧ ∀ ι [Fintype ι], Function.Surjective (f.app ι)


#print axioms dense
#print axioms no_symmetry
#print axioms transports
#print axioms unique_map
end AbsoluteShtuka.Ranks.Hull
