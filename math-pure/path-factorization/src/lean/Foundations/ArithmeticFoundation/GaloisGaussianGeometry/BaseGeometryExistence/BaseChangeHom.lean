-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.ResidueData
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.FiltrationStepCardinality
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.BaseChange
public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.Length

@[expose] public section

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem arithmetic_action_eq_algebra_map [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    arithmeticAction W (t.map (algebraMap K K')) x = arithmeticAction W t x := by
  funext k
  simp only [arithmetic_action_eq_sum, Matrix.map_apply, algebraMap_smul]

theorem arithmetic_action_eq_restrict_scalars [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (arithmeticAction W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (arithmeticAction W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmetic_action_eq_algebra_map]

theorem comap_eq_restrict_scalars_base_change_hom [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (arithmeticAction W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (arithmeticAction W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmetic_action_eq_algebra_map]

theorem comap_eq_restrict_scalars (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem algebra_map_int_matrix_cast {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (intMatrixCast K t).map (algebraMap K K') = intMatrixCast K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : FiniteMassSubmoduleSystem.{0} K')

@[reducible] def compHomAlgebraMap : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] compHomAlgebraMap

theorem of_algebra_map_smul : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] of_algebra_map_smul

def submoduleBaseChangeHom (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem submodule_in_proof_base_change_hom : SubmoduleBotMemInfMemBotMemData K M.W (submoduleBaseChangeHom K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, arithmetic_action_eq_restrict_scalars t B⟩
  aMemComap t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.comap_mem (t.map (algebraMap K K')) hC, comap_eq_restrict_scalars_base_change_hom t C⟩

def submoduleSystemBaseChangeHom : SubmoduleSystem.{0} K := SubmoduleSystem.subringLinearMap M.W (submoduleBaseChangeHom K M) (submodule_in_proof_base_change_hom K M)

theorem restrict_scalars_eq_a {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (submoduleSystemBaseChangeHom K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def subSubmoduleSystemBaseChangeHom (ι : Type) [Fintype ι] : M.Sub ι ≃o (submoduleSystemBaseChangeHom K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(restrict_scalars_eq_a K M A.2).choose, (restrict_scalars_eq_a K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (restrict_scalars_eq_a K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem algebra_map_identity_base_change_hom (t : Matrix κ ι K) (B : M.Sub ι) :
    subSubmoduleSystemBaseChangeHom K M κ (B.map (t.map (algebraMap K K'))) = (subSubmoduleSystemBaseChangeHom K M ι B).map t :=
  Subtype.ext (arithmetic_action_eq_restrict_scalars t B.1)

theorem comap_submodule_identity_base_geometry_existence (t : Matrix κ ι K) (B : M.Sub κ) :
    subSubmoduleSystemBaseChangeHom K M ι (B.comap (t.map (algebraMap K K'))) = (subSubmoduleSystemBaseChangeHom K M κ B).comap t :=
  Subtype.ext (comap_eq_restrict_scalars_base_change_hom t B.1)

theorem algebra_map_identity_matrix (t : Matrix κ ι K) (A : (submoduleSystemBaseChangeHom K M).Sub ι) :
    (subSubmoduleSystemBaseChangeHom K M κ).symm (A.map t) =
        ((subSubmoduleSystemBaseChangeHom K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, algebra_map_identity_base_change_hom, OrderIso.apply_symm_apply]

theorem comap_submodule_identity_base_change_hom_base_geometry_existence (t : Matrix κ ι K) (A : (submoduleSystemBaseChangeHom K M).Sub κ) :
    (subSubmoduleSystemBaseChangeHom K M ι).symm (A.comap t) =
        ((subSubmoduleSystemBaseChangeHom K M κ).symm A).comap (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, comap_submodule_identity_base_geometry_existence, OrderIso.apply_symm_apply]

theorem direct_sum_submodules_identity_base_change_hom (B : M.Sub ι) (C : M.Sub κ) :
    subSubmoduleSystemBaseChangeHom K M (ι ⊕ κ) (B.directSum C) = (subSubmoduleSystemBaseChangeHom K M ι B).directSum (subSubmoduleSystemBaseChangeHom K M κ C) :=
  Subtype.ext <| by
    show (ArithmeticProofFramework.directSum B.1 C.1).restrictScalars K =
        ArithmeticProofFramework.directSum (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [ArithmeticProofFramework.directSum, Submodule.restrictScalars_inf, comap_eq_restrict_scalars]

theorem submodule_system_identity_base_change_hom {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subSubmoduleSystemBaseChangeHom K M (ι × J) (SubmoduleSystem.Sub.pi B) = SubmoduleSystem.Sub.pi fun j => subSubmoduleSystemBaseChangeHom K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, comap_eq_restrict_scalars]

variable (K M) in
abbrev relBaseChangeHom {ι : Type} [Fintype ι] (A B : (submoduleSystemBaseChangeHom K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((subSubmoduleSystemBaseChangeHom K M ι).symm A) ((subSubmoduleSystemBaseChangeHom K M ι).symm B)

variable (K M) in
theorem submodule_system_rel_base_geometry_existence : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (submoduleSystemBaseChangeHom K M) (relBaseChangeHom K M) where
  rel_eq_zero h := M.rel_eq_zero_of_le ((subSubmoduleSystemBaseChangeHom K M _).symm.monotone h)
  hRelIdentity A B := by simp only [relBaseChangeHom, map_inf, M.rel_inf]
  rel_add h h' := M.rel_add ((subSubmoduleSystemBaseChangeHom K M _).symm.monotone h)
      ((subSubmoduleSystemBaseChangeHom K M _).symm.monotone h')
  rel_map t A B := by
    simp only [relBaseChangeHom, map_sup, algebra_map_identity_matrix, comap_submodule_identity_base_change_hom_base_geometry_existence]
    exact M.rel_map _ _ _

variable (K M) in
theorem submodule_system_rel_base_change_hom : StrictSubRelRelMapDataMeasuredSubmoduleSystem (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemBaseChangeHom K M) (relBaseChangeHom K M)
    (submodule_system_rel_base_geometry_existence K M)) where
  strict h := (subSubmoduleSystemBaseChangeHom K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (subSubmoduleSystemBaseChangeHom K M _).symm (A n))
        ((subSubmoduleSystemBaseChangeHom K M _).symm.monotone.comp hA) h
      exact ⟨subSubmoduleSystemBaseChangeHom K M _ B, fun n => by simpa [relBaseChangeHom] using le n, by
          simpa [relBaseChangeHom] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (subSubmoduleSystemBaseChangeHom K M _).symm (A n))
        ((subSubmoduleSystemBaseChangeHom K M _).symm.monotone.comp_antitone hA) h
      exact ⟨subSubmoduleSystemBaseChangeHom K M _ B, fun n => by simpa [relBaseChangeHom] using le n, by
          simpa [relBaseChangeHom] using lim⟩⟩
  fin := by simpa [relBaseChangeHom] using M.fin

variable (K M) in
def submoduleSystemRelBaseChangeHom : FiniteMassSubmoduleSystem.{0} K :=
  FiniteMassSubmoduleSystem.subringLinearMap (MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemBaseChangeHom K M) (relBaseChangeHom K M) (submodule_system_rel_base_geometry_existence K M))
      (submodule_system_rel_base_change_hom K M)

variable (K M) in
def subBaseChangeHom (ι : Type) [Fintype ι] : M.Sub ι ≃o (submoduleSystemRelBaseChangeHom K M).Sub ι := subSubmoduleSystemBaseChangeHom K M ι

theorem algebra_map_identity_base_change_hom_base_geometry_existence (t : Matrix κ ι K) (B : M.Sub ι) :
    subBaseChangeHom K M κ (B.map (t.map (algebraMap K K'))) = (subBaseChangeHom K M ι B).map t :=
  algebra_map_identity_base_change_hom t B

theorem comap_submodule_identity_base_change_hom (t : Matrix κ ι K) (B : M.Sub κ) :
    subBaseChangeHom K M ι (B.comap (t.map (algebraMap K K'))) = (subBaseChangeHom K M κ B).comap t :=
  comap_submodule_identity_base_geometry_existence t B

theorem algebra_map_identity_base_geometry_existence (t : Matrix κ ι K) (A : (submoduleSystemRelBaseChangeHom K M).Sub ι) :
    (subBaseChangeHom K M κ).symm (A.map t) =
        ((subBaseChangeHom K M ι).symm A).map (t.map (algebraMap K K')) :=
  algebra_map_identity_matrix t A

theorem comap_submodule_identity_base_change_hom_matrix (t : Matrix κ ι K) (A : (submoduleSystemRelBaseChangeHom K M).Sub κ) :
    (subBaseChangeHom K M ι).symm (A.comap t) =
        ((subBaseChangeHom K M κ).symm A).comap (t.map (algebraMap K K')) :=
  comap_submodule_identity_base_change_hom_base_geometry_existence t A

theorem direct_sum_submodules_identity_base_geometry_existence (B : M.Sub ι) (C : M.Sub κ) :
    subBaseChangeHom K M (ι ⊕ κ) (B.directSum C) = (subBaseChangeHom K M ι B).directSum (subBaseChangeHom K M κ C) :=
  direct_sum_submodules_identity_base_change_hom B C

theorem submodule_system_identity_base_change_hom_base_geometry_existence {J : Type} [Fintype J] (B : J → M.Sub ι) :
    subBaseChangeHom K M (ι × J) (SubmoduleSystem.Sub.pi B) = SubmoduleSystem.Sub.pi fun j => subBaseChangeHom K M ι (B j) :=
  submodule_system_identity_base_change_hom B

theorem rel_to_real_base_change_hom (A : (submoduleSystemRelBaseChangeHom K M).Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := submoduleSystemRelBaseChangeHom K M) A = FiniteMassSubmoduleSystem.rank ((subBaseChangeHom K M ι).symm A) := by
  show (M.rel ((subSubmoduleSystemBaseChangeHom K M ι).symm A) ((subSubmoduleSystemBaseChangeHom K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem order_iso_symm_apply_apply (B : M.Sub ι) : FiniteMassSubmoduleSystem.rank (M := submoduleSystemRelBaseChangeHom K M) (subBaseChangeHom K M ι B) =
    FiniteMassSubmoduleSystem.rank B := by
  rw [rel_to_real_base_change_hom, OrderIso.symm_apply_apply]

theorem submodule_system_identity_base_geometry_existence {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) (subBaseChangeHom K M Unit (U i)) : (submoduleSystemRelBaseChangeHom K M).Sub ρ) =
      subBaseChangeHom K M ρ (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [FiniteMassSubmoduleSystem.submodule_system_identity_length (M := submoduleSystemRelBaseChangeHom K M) v fun i => subBaseChangeHom K M Unit (U i),
    FiniteMassSubmoduleSystem.submodule_system_identity_length (M := M) (v.map (algebraMap K K')) U, ← submodule_system_identity_base_change_hom_base_geometry_existence, ← algebra_map_identity_base_change_hom_base_geometry_existence]
  rfl

def appToFunBaseChangeHom {G : Type} [Group G] (a : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M) : FiniteMassSubmoduleSystem.ClosedAppSubAppData G (submoduleSystemRelBaseChangeHom K M) where
  hom g :=
    { app ι _ :=
        { toFun A := subBaseChangeHom K M ι ((a.hom g).app ι ((subBaseChangeHom K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      app_map t A := by
        show subBaseChangeHom K M _ ((a.hom g).app _ ((subBaseChangeHom K M _).symm (A.map t))) =
          (subBaseChangeHom K M _ ((a.hom g).app _ ((subBaseChangeHom K M _).symm A))).map t
        rw [algebra_map_identity_base_geometry_existence, (a.hom g).app_map, algebra_map_identity_base_change_hom_base_geometry_existence]
      app_comap t A := by
        show subBaseChangeHom K M _ ((a.hom g).app _ ((subBaseChangeHom K M _).symm (A.comap t))) =
          (subBaseChangeHom K M _ ((a.hom g).app _ ((subBaseChangeHom K M _).symm A))).comap t
        rw [comap_submodule_identity_base_change_hom_matrix, (a.hom g).app_comap, comap_submodule_identity_base_change_hom] }
  one ι _ A := by
    show subBaseChangeHom K M ι ((a.hom 1).app ι ((subBaseChangeHom K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show subBaseChangeHom K M ι ((a.hom (g * h)).app ι ((subBaseChangeHom K M ι).symm A)) =
      subBaseChangeHom K M ι ((a.hom g).app ι ((subBaseChangeHom K M ι).symm
        (subBaseChangeHom K M ι ((a.hom h).app ι ((subBaseChangeHom K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  logLeNatAbs g ι _ A := by
    show FiniteMassSubmoduleSystem.rank (M := submoduleSystemRelBaseChangeHom K M)
        (subBaseChangeHom K M ι ((a.hom g).app ι ((subBaseChangeHom K M ι).symm A))) = _
    rw [order_iso_symm_apply_apply, a.logLeNatAbs, rel_to_real_base_change_hom]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem}
  {b : SpecializationData A.M T}

theorem res_monotone (r : ResidueData A b K') :
    r.res.SubSubgroupEquivTopPairData (submoduleSystemRelBaseChangeHom K r.res.M)
        ⟨subBaseChangeHom K r.res.M Unit, (subBaseChangeHom K r.res.M Unit).monotone⟩
      (appToFunBaseChangeHom (⟨r.res.act, r.res.rank_act⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) r.res.M)) where
  logLeNatAbs := order_iso_symm_apply_apply
  top := (subBaseChangeHom K r.res.M Unit).map_top
  act g S := by
    show subBaseChangeHom K _ Unit ((r.res.act.hom g).app Unit
        ((subBaseChangeHom K _ Unit).symm (subBaseChangeHom K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show FiniteMassSubmoduleSystem.rank (subBaseChangeHom K _ Unit _ ⊓ subBaseChangeHom K _ Unit _) = FiniteMassSubmoduleSystem.rank _
    rw [← map_inf, order_iso_symm_apply_apply]
  power c _ _ _ _ v x a hx := by
    show FiniteMassSubmoduleSystem.rank (M := submoduleSystemRelBaseChangeHom K r.res.M)
        (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => v k i) (subBaseChangeHom K _ Unit _)) =
      FiniteMassSubmoduleSystem.rank (M := submoduleSystemRelBaseChangeHom K r.res.M)
          (⨆ i, SubmoduleSystem.Sub.columnImage (fun k => v k i) (subBaseChangeHom K _ Unit _))
    rw [submodule_system_identity_base_geometry_existence, submodule_system_identity_base_geometry_existence, order_iso_symm_apply_apply, order_iso_symm_apply_apply]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def resResMonotone (r : ResidueData A b K') : ResidueData A b K where
  res := (res_monotone K r).cardIdentity
  red {ι} _ := ⟨fun S => subBaseChangeHom K r.res.M ι (r.red S), fun _ _ h =>
      (subBaseChangeHom K r.res.M ι).monotone (r.red.monotone h)⟩
  rank_reduction S := (order_iso_symm_apply_apply _).trans (r.rank_reduction S)
  reduce_step x a hx := congrArg (subBaseChangeHom K r.res.M Unit) (r.reduce_step x a hx)
  reduce_action g ι _ S := by
    show subBaseChangeHom K _ ι (r.red _) = subBaseChangeHom K _ ι ((r.res.act.hom g).app ι
      ((subBaseChangeHom K _ ι).symm (subBaseChangeHom K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.reduce_action]
  reduce_direct_sum S S' := by
    show subBaseChangeHom K _ _ (r.red (S.directSum S')) =
        (subBaseChangeHom K _ _ (r.red S)).directSum (subBaseChangeHom K _ _ (r.red S'))
    rw [r.reduce_direct_sum, direct_sum_submodules_identity_base_geometry_existence]
  polynomial_identity_bound t S := by
    obtain ⟨le, rel⟩ := r.polynomial_identity_bound t S
    have e : (subBaseChangeHom K r.res.M _ (r.red S)).map (intMatrixCast K t) =
        subBaseChangeHom K r.res.M _ ((r.red S).map (intMatrixCast K' t)) := by
      rw [← algebra_map_identity_base_change_hom_base_geometry_existence, algebra_map_int_matrix_cast]
    refine ⟨?_, ?_⟩
    · show (subBaseChangeHom K r.res.M _ (r.red S)).map (intMatrixCast K t) ≤
          subBaseChangeHom K r.res.M _ (r.red _)
      rw [e]
      exact (subBaseChangeHom K r.res.M _).monotone le
    · show (submoduleSystemRelBaseChangeHom K r.res.M).rel (subBaseChangeHom K r.res.M _ (r.red _))
        ((subBaseChangeHom K r.res.M _ (r.red S)).map (intMatrixCast K t)) ≤ _
      rw [e]
      show r.res.M.rel ((subBaseChangeHom K r.res.M _).symm (subBaseChangeHom K r.res.M _ _))
        ((subBaseChangeHom K r.res.M _).symm (subBaseChangeHom K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def residueData (A : ArithmeticGaussianGeometry) (P : Nat.Primes) : ResidueData A.toGaussianGeometry (A.specializationData P) (AlgebraicClosureZMod P) where
  res := A.res P
  red := A.red P
  rank_reduction := A.rank_red P
  reduce_step := A.red_step_F P
  reduce_action := A.red_act P
  reduce_direct_sum := A.red_directSum P
  polynomial_identity_bound := A.map_red_le_and_rel_le P

end Arithmetic.AllDegreesForm

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework

theorem left_mul_matrix_identity_base_change_hom {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def baseChangeHomImpl {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem rel_app_eq {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [FiniteMassSubmoduleSystem.rel_eq_enn_real_lattice_system, RealValuedLattice.rel, FiniteMassSubmoduleSystem.sub_card_eq, ← InfHomClass.map_inf, B.hSubGt]

variable [Algebra.IsAlgebraic K K']

theorem gaussian_action_transport (A : GaussianGeometry K) {N : FiniteMassSubmoduleSystem.{0} K'} (B : FiniteMassSubmoduleSystem.BaseChange A.M N)
    {b : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.SubSubgroupEquivTopPairData N (baseChangeHomImpl B Unit) b where
  logLeNatAbs := B.hSubGt Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.hSubGt Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem app_card [Fintype K] {M : FiniteMassSubmoduleSystem.{0} K} {N : FiniteMassSubmoduleSystem.{0} K'}
    (B : FiniteMassSubmoduleSystem.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteMassSubmoduleSystem.rank (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := BasisTensorProductTheory.exists_matrix_over_finite_subextension t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (BasisTensorProductTheory.card_pos_length b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_identity_base_change_hom]

theorem exists_matrix_sub_base_change_hom [Fintype K] {A : GaussianGeometry ℚ} {T : ClosedSubmoduleSystem} {b : SpecializationData A.M T}
    (r : ResidueData A b K) :
    ∃ r' : ResidueData A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        FiniteMassSubmoduleSystem.rank (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_base_change (K' := K')
  obtain ⟨a, ha⟩ := B.sub_eq_app ⟨r.res.act, r.res.rank_act⟩
  refine ⟨{ res := (gaussian_action_transport r.res B fun g => ha g Unit).cardIdentity
            red := (baseChangeHomImpl B _).comp r.red
            rank_reduction := fun S => (B.hSubGt _ _).trans (r.rank_reduction S)
            reduce_step := fun x c hx => congrArg (B.app Unit) (r.reduce_step x c hx)
            reduce_action := fun g ι _ S => (congrArg (B.app ι) (r.reduce_action g ι S)).trans (ha g ι _).symm
            reduce_direct_sum := fun S S' => (congrArg (B.app _) (r.reduce_direct_sum S S')).trans (B.app_direct_sum _ _)
            polynomial_identity_bound := fun t S => ?_ }, fun t S => app_card B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.polynomial_identity_bound t S
  have e := B.kroneckerMapApplyOneApplyEq (intMatrixCast K t) (r.red S)
  rw [algebra_map_int_matrix_cast] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((rel_app_eq B _ _).trans_le rel)⟩

end Arithmetic.AllDegreesForm

end

end
