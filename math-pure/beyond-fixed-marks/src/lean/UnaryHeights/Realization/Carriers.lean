module

-- Stream realization adapted from the authors’ earlier vector construction.
public import UnaryHeights.Realization.Conclusion

@[expose] public section

/- The lattice remembers only its distinguished subspaces. We exhibit this
   even when all those spaces are generated and a vector action is given.
   The measure and Gaussian transport below specialize Measure and Geometry
   with the diagonal in the arbitrary product instead of the orbit. -/
noncomputable section
namespace StreamModel.Carriers
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.RadialMetricAction
open RankConstruction RankConstruction.Hull
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric
set_option maxHeartbeats 800000
variable (p : Nat.Primes)
abbrev B := omegaPrime.res p
abbrev W := (B p).M.W
abbrev Subspace (ι : Type) := (B p).M.Sub ι
abbrev copies := fun _ : W p => (B p).M.toSubmoduleSystem

def diagonal : (B p).M.toSubmoduleSystem.Hom (SubmoduleSystem.productSubmodules (copies p)) :=
  Hom.productHom (N:=copies p) fun _ => Hom.idImpl _

theorem stable :
    SubBotInfAppData (M:=SubmoduleSystem.productSubmodules (copies p)) (fun i _ => Set.range ((diagonal p).app i)) where
  bot i _ := ⟨⊥,(diagonal p).app_eq_bot⟩
  inf := by rintro i _ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩; exact ⟨_,(diagonal p).app_identity U V⟩
  sup := by rintro i _ _ _ ⟨U,rfl⟩ ⟨V,rfl⟩; exact ⟨_,(diagonal p).app_sup U V⟩
  map := by rintro i j _ _ t _ ⟨U,rfl⟩; exact ⟨_,(diagonal p).app_map t U⟩
  comap := by rintro i j _ _ t _ ⟨V,rfl⟩; exact ⟨_,(diagonal p).app_comap t V⟩

abbrev raw := (stable p).linearIndependentEqInl
def send : (B p).M.toSubmoduleSystem.Hom (raw p) :=
  (stable p).lift (diagonal p) (fun _ _ U => ⟨U,rfl⟩)
def back : (raw p).Hom (B p).M.toSubmoduleSystem :=
  (exists_component_hom (N:=copies p) 0).choose.comp (stable p).finsetInclusion

theorem round {ι} [Fintype ι] (U : Subspace p ι) :
    (back p).app ι ((send p).app ι U) = U :=
  (exists_component_hom (N:=copies p) 0).choose_spec ι (fun _ => U)

theorem cover (ι : Type) [Fintype ι] : Function.Surjective ((send p).app ι) := by
  intro X
  obtain ⟨U,e⟩ := (stable p).range_inclusion_app.le ⟨X,rfl⟩
  exact ⟨U,Subtype.ext (congrArg Subtype.val e :)⟩

theorem reverse_round {ι} [Fintype ι] (U : (raw p).Sub ι) :
    (send p).app ι ((back p).app ι U) = U := by
  obtain ⟨Y,rfl⟩ := cover p ι U
  rw [round]

def toRows (ι : Type) [Fintype ι] : Subspace p ι ≃o (raw p).Sub ι where
  toFun := (send p).app ι
  invFun := (back p).app ι
  left_inv := round p
  right_inv := reverse_round p
  map_rel_iff' := by
    intro U V
    constructor
    · intro e
      change (send p).app ι U ≤ (send p).app ι V at e
      have h := (back p).mono e
      rw [round,round] at h
      exact h
    · exact (send p).mono

theorem rows {ι} [Fintype ι] (U : Subspace p ι) (z : ι → W p → W p) :
    z ∈ ((send p).app ι U).val ↔ ∀ b, (fun i => z i b) ∈ U.val :=
  iff_submodule_mem_i_inf_product_submodules (N:=copies p) (S:=fun _ => U)

def measured : MeasuredSubmoduleSystem.{0} (AlgebraicClosureZMod p) where
  toSubmoduleSystem := raw p
  rel X Y := (B p).M.rel ((back p).app _ X) ((back p).app _ Y)
  rel_eq_zero_of_le h := (B p).M.rel_eq_zero_of_le ((back p).mono h)
  rel_inf X Y := by rw [Hom.app_identity, (B p).M.rel_inf]
  rel_add h k := (B p).M.rel_add ((back p).mono h) ((back p).mono k)
  rel_map t X Y := by rw [Hom.app_sup, Hom.app_map, Hom.app_comap, (B p).M.rel_map]

theorem rel_preserved {ι} [Fintype ι] (U V : Subspace p ι) :
    (measured p).rel ((send p).app ι U) ((send p).app ι V) = (B p).M.rel U V := by
  change (B p).M.rel ((back p).app _ _) ((back p).app _ _) = _
  rw [round,round]

def lattice : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p) where
  toMeasuredSubmoduleSystem := measured p
  strict := by
    intro ι _ X Y h
    exact (toRows p ι).symm.le_iff_le.mp ((B p).M.strict h)
  complete := RelAddEdistTheory.app_filter_iff (N:=measured p) (B p).M.complete (send p)
    (fun _ _ => cover _ _) (fun _ _ => rel_preserved p)
  fin := by
    change (B p).M.rel ((back p).app Unit ⊤) ((back p).app Unit ⊥) ≠ _
    rw [Hom.app_eq_top, Hom.app_eq_bot]
    exact (B p).M.fin

theorem send_dim : SubAppCondition (M:=(B p).M) (N:=lattice p) (send p) := by
  intro ι _ U
  unfold rank
  change ((measured p).rel ((send p).app ι U) ⊥).toReal = _
  erw [← (send p).app_eq_bot (ι:=ι),rel_preserved]

def move (g : renamingGroup MixedAlphabetIndex) := (send p).comp (((B p).act.hom g).comp (back p))

theorem on_move (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (U : Subspace p ι) :
    (move p g).app ι ((send p).app ι U) = (send p).app ι (((B p).act.hom g).app ι U) := by
  change (send p).app ι (((B p).act.hom g).app ι ((back p).app ι ((send p).app ι U))) = _
  rw [round]

def rotations : Action (renamingGroup MixedAlphabetIndex) (raw p) where
  hom := move p
  one ι _ U := by
    rw [← reverse_round p U,on_move,(B p).act.one]
  mul g h ι _ U := by
    rw [← reverse_round p U,on_move,on_move,on_move,(B p).act.mul]

theorem invariant (g : renamingGroup MixedAlphabetIndex) (ι : Type) [Fintype ι] (X : (raw p).Sub ι) :
    FiniteMassSubmoduleSystem.rank (M:=lattice p) (((rotations p).hom g).app ι X) = FiniteMassSubmoduleSystem.rank (M:=lattice p) X := by
  change FiniteMassSubmoduleSystem.rank (M:=lattice p) ((move p g).app ι X) = _
  erw [← reverse_round p X,on_move,send_dim p ι,send_dim p ι,(B p).rank_act]

abbrev forward : (B p).M.toSubmoduleSystem.Hom (lattice p).toSubmoduleSystem := send p
theorem aligned : SubAppCondition (M:=(B p).M) (N:=lattice p) (forward p) := send_dim p

def filtration (x : PartitionPath MixedAlphabetIndex) : (lattice p).F :=
  mapFiltration (forward p) (aligned p Unit) ((B p).F x)

theorem row_step (x : PartitionPath MixedAlphabetIndex) (a : ℝ) :
    (filtration p x).step a = (forward p).app Unit (((B p).F x).step a) := rfl

theorem row_meet (x y : PartitionPath MixedAlphabetIndex) (a b : ℝ) :
    FiniteMassSubmoduleSystem.rank (M := lattice p) ((filtration p x).step a ⊓ (filtration p y).step b) =
    FiniteMassSubmoduleSystem.rank (M := (B p).M) (((B p).F x).step a ⊓ ((B p).F y).step b) := by
  rw [row_step, row_step, ← Hom.app_identity, aligned p Unit]

theorem row_column_sum {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (AlgebraicClosureZMod p))
    (x : κ → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) :
    FiniteMassSubmoduleSystem.rank (M := lattice p) (⨆ i, Sub.columnImage (fun r => v r i) ((filtration p (x i)).step (a i))) =
    FiniteMassSubmoduleSystem.rank (M := (B p).M) (⨆ i, Sub.columnImage (fun r => v r i) (((B p).F (x i)).step (a i))) := by
  rw [← aligned p ρ (⨆ i, Sub.columnImage (fun r => v r i) (((B p).F (x i)).step (a i)))]
  simp only [← Finset.sup_univ_eq_iSup, Hom.app_eq_sup, Hom.app_column_image, row_step]

def geometry : GaussianGeometry (AlgebraicClosureZMod p) where
  M := lattice p
  mass := (aligned p).mass_eq.trans (B p).mass
  F := filtration p
  act := rotations p
  rank_act := invariant p
  act_step_eq_step_move g x a h := by
    exact (on_move p g _).trans (congrArg ((forward p).app Unit) ((B p).act_step_eq_step_move g x a h))
  chain := by
    intro I x y hx hy h u q r hp hq hr a b
    exact (row_meet p x y a b).trans ((B p).chain I x y hx hy h u q r hp hq hr a b)
  normal := by
    intro x y hx hy
    obtain ⟨u,q,r,h⟩ := (B p).normal x y hx hy
    exact ⟨u,q,r,fun a b => (row_meet p x y a b).trans (h a b)⟩
  scale t x ht hx := by
    unfold filtration
    rw [(B p).scale t x ht hx, FiniteMassSubmoduleSystem.map_filtration_smul]
  add I J x y hx hy h := by
    unfold filtration
    rw [(B p).add I J x y hx hy h, FiniteMassSubmoduleSystem.cone_identity]
  lift t I x hx := by
    unfold filtration
    rw [(B p).lift t I x hx, FiniteMassSubmoduleSystem.cone_identity, FiniteMassSubmoduleSystem.map_filtration_smul]
  dist_lift t I x y hx hy := by
    unfold filtration
    rw [(isometry_cone _ _).dist_eq, (isometry_cone _ _).dist_eq, (B p).dist_lift t I x y hx hy]
  power := by
    intro m c ρ κ _ _ v x a hx
    refine (row_column_sum p v (fun i => c.pow (x i)) a).trans ?_
    exact ((B p).power c v x a hx).trans
      (row_column_sum p v (fun i => PartitionPath.listSum (List.ofFn (x i))) a).symm

def larger : ArithmeticGaussianGeometry := { omegaPrime with
  res := fun p => geometry p
  red := fun p {ι} _ =>
    ⟨fun S => (forward p).app ι (omegaPrime.red p S),
      fun _ _ h => (forward p).mono ((omegaPrime.red p).monotone h)⟩
  rank_red := fun p {_} _ S => (aligned p _ _).trans (omegaPrime.rank_red p S)
  red_step_F := fun p x a h => congrArg ((forward p).app Unit) (omegaPrime.red_step_F p x a h)
  red_act := fun p g ι _ S =>
    (congrArg ((forward p).app ι) (omegaPrime.red_act p g ι S)).trans
      (on_move p g _).symm
  red_directSum := fun p {_ _} _ _ S T =>
    (congrArg ((forward p).app _) (omegaPrime.red_directSum p S T)).trans
      ((forward p).app_direct_sum _ _)
  map_red_le_and_rel_le := by
    intro p ι κ _ _ t S
    let u := intMatrixCast (AlgebraicClosureZMod p) t
    let X := omegaPrime.red p (S.map (intMatrixCast ℚ t))
    let Y := omegaPrime.red p S
    change ((forward p).app ι Y).map u ≤ (forward p).app κ X ∧
      (lattice p).rel ((forward p).app κ X) (((forward p).app ι Y).map u) ≤ _
    rw [← Hom.app_map, (aligned p).rel]
    exact ⟨(forward p).mono (omegaPrime.map_red_le_and_rel_le p t S).1, (omegaPrime.map_red_le_and_rel_le p t S).2⟩ }

theorem omega_profile (p : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (AlgebraicClosureZMod p)) (S : omegaPrime.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := (larger.res p).M) ((larger.red p S).map t) =
    FiniteMassSubmoduleSystem.rank (M := (omegaPrime.res p).M) ((omegaPrime.red p S).map t) := by
  change FiniteMassSubmoduleSystem.rank (M := lattice p) (((forward p).app ι (omegaPrime.red p S)).map t) = _
  rw [← Hom.app_map, aligned p κ]

theorem omega_valid : FixedRanks larger := by
  intro l ι κ _ _ t S
  exact (omega_profile l _ S).trans ((StreamModel.omega_valid l t S).trans (omega_profile l t S).symm)

end StreamModel.Carriers
