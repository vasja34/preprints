module

-- Generation and minimality in the special fibres.
-- These statements apply before a witness is chosen.
public import AbsoluteShtuka.Construction.GeneratedHull

@[expose] public section


noncomputable section
namespace AbsoluteShtuka.Ranks.Hull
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
    change rank (M := carrier A l) (resMap A l S) = _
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
    rank (M := ((minimal A).res p).M) (((minimal A).red p S).map t) =
    rank (M := (A.res p).M) ((A.red p S).map t) := by
  change rank (M := carrier A p) ((resMap A p S).map t) = _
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

end AbsoluteShtuka.Ranks.Hull
