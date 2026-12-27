-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.FiniteMassSystems.ComapSubmodule

@[expose] public section

open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem FiniteMassSubmoduleSystem
universe u

variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}

theorem exists_matrix_over_finite_subextension [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t : Matrix κ ι K')
    (F₀ : IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F : IntermediateField K K') (_ : FiniteDimensional K F) (s : Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T : Set K' := Set.range fun p : κ × ι => t p.1 p.2
  have : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem : ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right : _ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩

def TendstoHeightPushCondition (M : SubmoduleSystem.{u} K) (S : Submodule K' (ι → K' ⊗[K] M.W)) : Prop :=
  ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
    (X : M.Sub (ι × n)), SubmoduleSystemBasisSubmoduleRetData b S X

theorem SubmoduleSystemBasisSubmoduleRetData.of_basis_in_proof {M : SubmoduleSystem.{u} K} {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n]
    {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    TendstoHeightPushCondition M S := ⟨F, n, _, inferInstance, b, X, h⟩

variable {M : FiniteMassSubmoduleSystem.{u} K} [Fintype ι] [Fintype κ]

theorem card_pos_length {F n : Type} [Field F] [Algebra K F] [Fintype n] (b : Module.Basis n K F) :
    (0 : ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem surjective_eq_rel (S : Submodule K' (ι → K' ⊗[K] M.W)) : ∃ r : ℝ,
    ∀ (F : IntermediateField K K') (n : Type) [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
      (X : M.Sub (ι × n)), SubmoduleSystemBasisSubmoduleRetData b S X → rank X = Fintype.card n * r := by
  by_cases hS : TendstoHeightPushCondition M.toSubmoduleSystem S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.of_basis_in_proof).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨rank (M := M) X₀ / Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have : FiniteDimensional K F₀ := .of_basis b₀
  have : FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F : IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.some_injective_hc_eq k
  have := card_pos_length b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (card_pos_length c).ne' ?_
  linear_combination Fintype.card n * e₀ - Fintype.card n₀ * e

def lengthInProof (S : Submodule K' (ι → K' ⊗[K] M.W)) : ℝ := (surjective_eq_rel S).choose

theorem SubmoduleSystemBasisSubmoduleRetData.rel_identity_comap_submodule {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S X) :
    rank X = Fintype.card n * lengthInProof S := (surjective_eq_rel S).choose_spec F n b X h

variable [Algebra.IsAlgebraic K K']

theorem polynomial_ne_num {S : Submodule K' (ι → K' ⊗[K] M.W)} {T : Submodule K' (κ → K' ⊗[K] M.W)}
    (hS : TendstoHeightPushCondition M.toSubmoduleSystem S) (hT : TendstoHeightPushCondition M.toSubmoduleSystem T) (t : Matrix κ ι K') :
    ∃ (F : IntermediateField K K') (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Module.Basis n K F)
      (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) (s : Matrix κ ι F),
      SubmoduleSystemBasisSubmoduleRetData b S X ∧ SubmoduleSystemBasisSubmoduleRetData b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have : FiniteDimensional K F₁ := .of_basis b₁
  have : FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := exists_matrix_over_finite_subextension t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩

omit [Algebra.IsAlgebraic K K'] in
theorem fin_basis_intermediate_field_length {M : SubmoduleSystem.{u} K} (A : M.Sub ι) : TendstoHeightPushCondition M (toAffinePoint K' A.1) :=
  (SubmoduleSystemBasisSubmoduleRetData.to_affine_point (Module.finBasis K (⊥ : IntermediateField K K')) A).of_basis_in_proof

theorem bot_mem_fin_basis_gt (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleBotMemInfMemBotMemData K' (K' ⊗[K] M.W) fun _ => {S | TendstoHeightPushCondition M.toSubmoduleSystem S} where
  bot_mem _ _ := (SubmoduleSystemBasisSubmoduleRetData.number_field_eq_one (Module.finBasis K (⊥ : IntermediateField K K'))).of_basis_in_proof
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomial_ne_num hA hB 0
    exact (hX.degree_of_le_n hY).of_basis_in_proof
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomial_ne_num hA hB 0
    exact (hX.submodule_eq_top hY).of_basis_in_proof
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := polynomial_ne_num hA (fin_basis_intermediate_field_length ⊥) t
    exact (hX.map s).of_basis_in_proof
  aMemComap t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := polynomial_ne_num (fin_basis_intermediate_field_length ⊥) hB t
    exact (hY.comap_submodule s).of_basis_in_proof

variable (K') in
def submoduleSystemLength (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleSystem.{u} K' := SubmoduleSystem.subringLinearMap (K' ⊗[K] M.W) (fun _ => {S | TendstoHeightPushCondition M.toSubmoduleSystem S}) (bot_mem_fin_basis_gt M)

theorem rel_identity_le_of_mul_le_mul_left {S T : (submoduleSystemLength K' M).Sub ι} (h : S ≤ T) : lengthInProof (M := M) S.1 ≤ lengthInProof (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polynomial_ne_num S.2 T.2 0
  have := pow_le_pow_left_succ_le_succ_le ((hX.valuation_iff_comap hY).1 h)
  rw [hX.rel_identity_comap_submodule, hY.rel_identity_comap_submodule] at this
  exact le_of_mul_le_mul_left this (card_pos_length b)

theorem comap_submodule_enn_real (t : Matrix κ ι K') (S : (submoduleSystemLength K' M).Sub ι) (T : (submoduleSystemLength K' M).Sub κ) :
    lengthInProof (M := M) (S.map t ⊔ T).1 - lengthInProof (M := M) T.1 = lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T.comap t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := polynomial_ne_num S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (restrictScalarsMatrix b s) X Y)
  rw [rel_eq_sub le_sup_right, ← M.rel_inf, rel_eq_sub inf_le_left, ((hX.map s).submodule_eq_top hY).rel_identity_comap_submodule,
    (hX.degree_of_le_n (hY.comap_submodule s)).rel_identity_comap_submodule, hX.rel_identity_comap_submodule, hY.rel_identity_comap_submodule, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (card_pos_length b).ne' e

theorem submodule_system_gt_enn_real (M : FiniteMassSubmoduleSystem.{u} K) : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem (submoduleSystemLength K' M)
    fun S T => ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T).1) where
  rel_eq_zero h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  hRelIdentity A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (rel_identity_le_of_mul_le_mul_left h')) (sub_nonneg.2 (rel_identity_le_of_mul_le_mul_left h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, comap_submodule_enn_real]

variable (K') in
def submoduleSystemENNReal (M : FiniteMassSubmoduleSystem.{u} K) : MeasuredSubmoduleSystem.{u} K' :=
  MeasuredSubmoduleSystem.subringLinearMap (submoduleSystemLength K' M) (fun S T => ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ T).1)) (submodule_system_gt_enn_real M)

variable (K') in
def boundedLatticeHomSubLength (M : FiniteMassSubmoduleSystem.{u} K) (ι : Type) [Fintype ι] : BoundedLatticeHom (M.Sub ι) ((submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) where
  toFun A := ⟨toAffinePoint K' A.1, fin_basis_intermediate_field_length A⟩
  map_sup' A B := Subtype.ext (sub_eq_comap_submodule A B)
  map_inf' A B := Subtype.ext (submodule_forall_and_eq A B)
  map_top' := Subtype.ext (sub_eq_top_comap_submodule (M := M.toSubmoduleSystem))
  map_bot' := Subtype.ext (sub_eq_bot_comap_submodule (M := M.toSubmoduleSystem))

theorem algebra_map_identity_length (t : Matrix κ ι K) (A : M.Sub ι) :
    boundedLatticeHomSubLength K' M κ (A.map t) = (boundedLatticeHomSubLength K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (arithmetic_action_identity_comap_submodule t A)

theorem comap_submodule_identity_length (t : Matrix κ ι K) (B : M.Sub κ) :
    boundedLatticeHomSubLength K' M ι (B.comap t) = (boundedLatticeHomSubLength K' M κ B).comap (t.map (algebraMap K K')) := Subtype.ext (comap_submodule_eq_comap_comap_submodule t B)

theorem card_identity_intermediate_field {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] {b : Module.Basis n K F}
    {S : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι} {X : M.Sub (ι × n)} (h : SubmoduleSystemBasisSubmoduleRetData b S.1 X) :
    Fintype.card n * ((submoduleSystemENNReal K' M).rel S ⊥).toReal = rank X := by
  have h₀ : lengthInProof (M := M) (⊥ : (submoduleSystemLength K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((SubmoduleSystemBasisSubmoduleRetData.number_field_eq_one b).rel_identity_comap_submodule.symm.trans FiniteMassSubmoduleSystem.rank_bot)).resolve_left (card_pos_length b).ne'
  have h₁ : lengthInProof (M := M) (⊥ : (submoduleSystemLength K' M).Sub ι).1 ≤ lengthInProof (M := M) S.1 := rel_identity_le_of_mul_le_mul_left (bot_le (a := S))
  rw [h.rel_identity_comap_submodule]
  change _ * (ENNReal.ofReal (lengthInProof (M := M) S.1 - lengthInProof (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))

theorem card_identity_length {F : IntermediateField K K'} {n : Type} [Fintype n] [DecidableEq n] (b : Module.Basis n K F)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * ((submoduleSystemENNReal K' M).rel ((boundedLatticeHomSubLength K' M ι A).map (t.map F.val)) ⊥).toReal =
      rank (M := M) ((Sub.pi fun _ : n => A).map (restrictScalarsMatrix b t)) := card_identity_intermediate_field ((SubmoduleSystemBasisSubmoduleRetData.to_affine_point b A).map t)

theorem rel_identity_submodule_system_enn_real (A : M.Sub ι) : ((submoduleSystemENNReal K' M).rel (boundedLatticeHomSubLength K' M ι A) ⊥).toReal = rank A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (card_pos_length b).ne' ?_
  rw [card_identity_intermediate_field (S := boundedLatticeHomSubLength K' M ι A) (SubmoduleSystemBasisSubmoduleRetData.to_affine_point b A), submodule_system_eq_sum]
  simp

theorem s_identity_length (S : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) :
    ∃ (κ : Type) (_ : Fintype κ) (A : M.Sub κ) (t : Matrix ι κ K'), S = (boundedLatticeHomSubLength K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.u_eq_submodule⟩

theorem rel_distinct (S T : (submoduleSystemENNReal K' M).toSubmoduleSystem.Sub ι) : (submoduleSystemENNReal K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top

end ArithmeticProofFramework.BasisTensorProductTheory
