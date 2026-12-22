module

-- Adapted from the generated-hull rigidity and comparison arguments. No chosen witness.
public import UnaryHeights.Ranks.Minimal

@[expose] public section

noncomputable section
namespace RankConstruction.Hull
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

def resMap {ι : Type} [Fintype ι] : A.M.Sub ι →o (carrier A p).Sub ι where
  toFun x := Classical.choose (carried A p (.red x))
  monotone' := by
    intro x y h
    apply (iso_dim A p).valuation_iff_comap.mp
    exact (Classical.choose_spec (carried A p (.red x))).trans_le
      (((A.red p).monotone h).trans_eq (Classical.choose_spec (carried A p (.red y))).symm)

theorem lift_red {ι : Type} [Fintype ι] (x : A.M.Sub ι) :
    (inc A p).app ι (resMap A p x) = A.red p x :=
  Classical.choose_spec (carried A p (.red x))

def minimal : ArithmeticGaussianGeometry := { A with
  res := obj A
  red := fun l => resMap A l
  rank_red := by
    intro l ι _ S
    change FiniteMassSubmoduleSystem.rank (M := carrier A l) (resMap A l S) = _
    rw [← iso_dim A l ι, lift_red, A.rank_red]
  red_step_F := by
    intro l x a hx
    apply (iso_dim A l).injective_algebra_map
    exact (lift_red A l _).trans ((A.red_step_F l x a hx).trans (step_eq A l x a).symm)
  red_act := by
    intro l g ι _ S
    apply (iso_dim A l).injective_algebra_map
    change (inc A l).app ι (resMap A l _) = (inc A l).app ι ((shift A l g).app ι (resMap A l S))
    rw [lift_red,shift_eq,lift_red,A.red_act]
  red_directSum := by
    intro l ι κ _ _ S T
    apply (iso_dim A l).injective_algebra_map
    erw [Hom.app_direct_sum, lift_red, lift_red, lift_red, A.red_directSum]
  map_red_le_and_rel_le := by
    intro l ι κ _ _ t S
    constructor
    · apply (iso_dim A l).valuation_iff_comap.mp
      erw [Hom.app_map, lift_red, lift_red]
      exact (A.map_red_le_and_rel_le l t S).1
    · change (carrier A l).rel (resMap A l _) ((resMap A l S).map _) ≤ _
      rw [← (iso_dim A l).rel, Hom.app_map, lift_red, lift_red]
      exact (A.map_red_le_and_rel_le l t S).2 }

theorem profile {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod p))
    (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := ((minimal A).res p).M) (((minimal A).red p S).map t) =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) ((A.red p S).map t) := by
  change FiniteMassSubmoduleSystem.rank (M := carrier A p) ((resMap A p S).map t) = _
  rw [← iso_dim A p κ, Hom.app_map, lift_red]

theorem minimal_frob (h : FixedRanks A) : FixedRanks (minimal A) := by
  intro l ι κ _ _ t S
  exact (profile A l _ S).trans ((h l t S).trans (profile A l t S).symm)

theorem lift_made {ι} [Fintype ι] {X : (A.res p).M.Sub ι} (h : Made A p X) :
    ∃ Y : (carrier A p).Sub ι, Made (minimal A) p Y ∧ (inc A p).app ι Y = X := by
  induction h with
  | red S => exact ⟨resMap A p S, Made.red (A := minimal A) (p := p) S, lift_red A p S⟩
  | step x a => exact ⟨(cut A p x).step a, .step x a, step_eq A p x a⟩
  | zero i => exact ⟨⊥, .zero i, (inc A p).app_eq_bot⟩
  | meet _ _ ih ik =>
    obtain ⟨Y,hy,rfl⟩ := ih
    obtain ⟨Z,hz,rfl⟩ := ik
    exact ⟨Y ⊓ Z, .meet hy hz, (inc A p).app_identity _ _⟩
  | join _ _ ih ik =>
    obtain ⟨Y,hy,rfl⟩ := ih
    obtain ⟨Z,hz,rfl⟩ := ik
    exact ⟨Y ⊔ Z, .join hy hz, (inc A p).app_sup _ _⟩
  | image t _ ih =>
    obtain ⟨Y,hy,rfl⟩ := ih
    exact ⟨Y.map t, .image t hy, (inc A p).app_map _ _⟩
  | pre t _ ih =>
    obtain ⟨Y,hy,rfl⟩ := ih
    exact ⟨Y.comap t, .pre t hy, (inc A p).app_comap _ _⟩
  | move g _ ih =>
    obtain ⟨Y,hy,rfl⟩ := ih
    exact ⟨(shift A p g).app _ Y, .move g hy, shift_eq A p g Y⟩

def Generated : Prop := ∀ ι [Fintype ι], ∀ U, U ∈ hull A p ι
theorem dense : Generated (minimal A) p := by
  intro ι _ U ε he
  obtain ⟨X,hX,d⟩ := (laws A p).range_inclusion_app.le ⟨U,rfl⟩ ε he
  obtain ⟨Y,hY,rfl⟩ := lift_made A p hX
  exact ⟨Y,hY,((iso_dim A p).rank_distance_app U Y).symm.trans_lt d⟩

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

end RankConstruction.Hull
namespace RankConstruction.Hull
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

end RankConstruction.Hull
