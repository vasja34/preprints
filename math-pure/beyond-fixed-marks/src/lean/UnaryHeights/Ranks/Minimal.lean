module

public import UnaryHeights.Ranks.Arithmetic
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.AppBot

@[expose] public section

/-! Restrict all reductions to their closed marked parts. -/
noncomputable section
namespace RankConstruction
namespace Hull
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RealValuedLattice ArithmeticProofFramework.RadialMetricAction
variable (A : ArithmeticGaussianGeometry) (p : Nat.Primes)

inductive Made : ∀ {ι : Type} [Fintype ι], (A.res p).M.Sub ι → Prop where
  | red {ι} [Fintype ι] (S : A.M.Sub ι) : Made (A.red p S)
  | step (x a) : Made (((A.res p).F x).step a)
  | zero (ι) [Fintype ι] : Made (⊥ : (A.res p).M.Sub ι)
  | meet {ι} [Fintype ι] {U V : (A.res p).M.Sub ι} : Made U → Made V → Made (U ⊓ V)
  | join {ι} [Fintype ι] {U V : (A.res p).M.Sub ι} : Made U → Made V → Made (U ⊔ V)
  | image {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod p)) {U} : Made U → Made (Sub.map t U)
  | pre {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgebraicClosureZMod p)) {V} : Made V → Made (Sub.comap t V)
  | move (g) {ι} [Fintype ι] {U} : Made U → Made (((A.res p).act.hom g).app ι U)

def terms (ι : Type) [Fintype ι] : Set ((A.res p).M.Sub ι) := {U | Made A p U}
theorem stable : SubBotInfAppData (M := (A.res p).M.toSubmoduleSystem) (terms A p) :=
  ⟨fun i _ => .zero i, .meet, .join, fun t _ => .image t, fun t _ => .pre t⟩

def hull (ι : Type) [Fintype ι] := rankClosure (L := (A.res p).M.Sub ι) (terms A p ι)
theorem laws : SubBotInfAppData (M := (A.res p).M.toSubmoduleSystem) (hull A p) :=
  closed_under_generated (M := (A.res p).M) (stable A p)

def carrier : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p) :=
  FiniteMassSubmoduleSystem.subringLinearMap _ (sub_rel (M := (A.res p).M) (laws A p) fun _ _ => (s_inclusion_antisymm_eq _).le)

abbrev inc : (carrier A p).toSubmoduleSystem.Hom (A.res p).M.toSubmoduleSystem := (laws A p).finsetInclusion
theorem iso_dim : SubAppCondition (M := carrier A p) (N := (A.res p).M) (inc A p) := fun _ _ _ => rfl

theorem carried {ι : Type} [Fintype ι] {U : (A.res p).M.Sub ι} (h : Made A p U) :
    U ∈ Set.range ((inc A p).app ι) :=
  (laws A p).range_inclusion_app.ge (subset_rank_closure (terms A p ι) h)

theorem available (x : PartitionPath MixedAlphabetIndex) :
    (A.res p).F x ∈ Set.range (mapFiltration (inc A p) (iso_dim A p Unit)) := by
  rw [show Set.range (mapFiltration (inc A p) (iso_dim A p Unit)) =
        {y | ∀ a, y.step a ∈ Set.range ((inc A p).app Unit)} from
      L2Filtration.range_map_rank_preserving _ (iso_dim A p Unit) (inc A p).app_eq_top (inc A p).app_identity]
  exact fun a => carried A p (.step x a)

def cut (x : PartitionPath MixedAlphabetIndex) : (carrier A p).F :=
  Classical.choose (available A p x)

theorem cut_eq (x : PartitionPath MixedAlphabetIndex) :
    mapFiltration (inc A p) (iso_dim A p Unit) (cut A p x) = (A.res p).F x := by
  unfold cut
  exact Classical.choose_spec (available A p x)

theorem step_eq (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    (inc A p).app Unit ((cut A p x).step a) = ((A.res p).F x).step a :=
  congrArg (fun y => y.step a) (cut_eq A p x)

theorem stable_move (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι]
    (U : (carrier A p).Sub ι) :
    ((A.res p).act.hom g).app ι ((inc A p).app ι U) ∈ hull A p ι := by
  intro ε he
  obtain ⟨V,hV,d⟩ := (laws A p).range_inclusion_app.le ⟨U,rfl⟩ ε he
  have hg : SubAppCondition (M := (A.res p).M) (N := (A.res p).M) ((A.res p).act.hom g) :=
    (A.res p).rank_act g
  exact ⟨_, Made.move g hV, (hg.rank_distance_app _ _).trans_lt d⟩

def shift (g : renamingGroup MixedAlphabetIndex) : (carrier A p).toSubmoduleSystem.Hom (carrier A p).toSubmoduleSystem :=
  (laws A p).lift (((A.res p).act.hom g).comp (inc A p)) (fun _ _ U => stable_move A p g U)

theorem shift_eq (g : renamingGroup MixedAlphabetIndex) {ι} [Fintype ι] (U : (carrier A p).Sub ι) :
    (inc A p).app ι ((shift A p g).app ι U) =
      ((A.res p).act.hom g).app ι ((inc A p).app ι U) := rfl

def action : SubmoduleSystem.Action (renamingGroup MixedAlphabetIndex) (carrier A p).toSubmoduleSystem where
  hom := shift A p
  one ι _ U := by apply (iso_dim A p).injective_algebra_map; rw [shift_eq, (A.res p).act.one]
  mul g h ι _ U := by
    apply (iso_dim A p).injective_algebra_map
    rw [shift_eq, shift_eq, shift_eq, (A.res p).act.mul]

theorem meet_eq (x y : PartitionPath MixedAlphabetIndex) (a b : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := carrier A p) ((cut A p x).step a ⊓ (cut A p y).step b) =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (((A.res p).F x).step a ⊓ ((A.res p).F y).step b) := by
  rw [← iso_dim A p Unit, Hom.app_identity, step_eq, step_eq]

theorem sum_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (AlgebraicClosureZMod p))
    (x : κ → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := carrier A p) (⨆ i, Sub.columnImage (fun r => v r i) ((cut A p (x i)).step (a i))) =
    FiniteMassSubmoduleSystem.rank (M := (A.res p).M) (⨆ i, Sub.columnImage (fun r => v r i) (((A.res p).F (x i)).step (a i))) := by
  rw [← iso_dim A p ρ, (iso_dim A p).app_i_sup]
  simp only [Hom.app_column_image, step_eq]

def obj : GaussianGeometry (AlgebraicClosureZMod p) where
  M := carrier A p
  mass := (iso_dim A p).mass_eq.symm.trans (A.res p).mass
  F := cut A p
  act := action A p
  rank_act g ι _ U := by
    change FiniteMassSubmoduleSystem.rank (M := carrier A p) ((shift A p g).app ι U) = _
    rw [← iso_dim A p ι, shift_eq, (A.res p).rank_act, iso_dim A p ι]
  act_step_eq_step_move g x a h := by
    apply (iso_dim A p).injective_algebra_map
    rw [action, shift_eq, step_eq, step_eq, (A.res p).act_step_eq_step_move g x a h]
  chain := by
    intro I x y hx hy h r s t hr hs ht a b
    exact (meet_eq A p x y a b).trans ((A.res p).chain I x y hx hy h r s t hr hs ht a b)
  normal := by
    intro x y hx hy
    obtain ⟨r,s,t,h⟩ := (A.res p).normal x y hx hy
    exact ⟨r,s,t,fun a b => (meet_eq A p x y a b).trans (h a b)⟩
  scale t x ht hx := by
    apply (isometry_cone (inc A p) (iso_dim A p Unit)).injective
    rw [FiniteMassSubmoduleSystem.map_filtration_smul, cut_eq, cut_eq, (A.res p).scale t x ht hx]
  add I J x y hx hy h := by
    apply (isometry_cone (inc A p) (iso_dim A p Unit)).injective
    rw [FiniteMassSubmoduleSystem.cone_identity, cut_eq, cut_eq, cut_eq, (A.res p).add I J x y hx hy h]
  lift t I x hx := by
    apply (isometry_cone (inc A p) (iso_dim A p Unit)).injective
    rw [FiniteMassSubmoduleSystem.cone_identity, FiniteMassSubmoduleSystem.map_filtration_smul, cut_eq, cut_eq, cut_eq, (A.res p).lift t I x hx]
  dist_lift t I x y hx hy := by
    have h := (isometry_cone (inc A p) (iso_dim A p Unit)).dist_eq
    rw [← h, ← h (cut A p x), cut_eq, cut_eq, cut_eq, cut_eq, (A.res p).dist_lift t I x y hx hy]
  power := by
    intro m c ρ κ _ _ v x a hx
    refine (sum_eq A p v (fun i => c.pow (x i)) a).trans ?_
    exact ((A.res p).power c v x a hx).trans
      (sum_eq A p v (fun i => PartitionPath.listSum (List.ofFn (x i))) a).symm

end Hull
end RankConstruction
