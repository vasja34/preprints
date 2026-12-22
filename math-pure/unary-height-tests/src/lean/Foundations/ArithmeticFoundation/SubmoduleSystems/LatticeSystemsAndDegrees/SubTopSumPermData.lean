-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
open SubmoduleSystem.Sub
variable {A : ArithmeticGaussianGeometry} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem iff_sub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmetic_action_identity_s_identity e.symm _ (by simp [reindexMatrix]) fun k i hi => by simpa [reindexMatrix, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem flat_iff_elim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [arithmetic_action_eq_sum, inclRightMatrix, Sum.inr.injEq]
  rw [submodule_system_iff_arithmetic_action, key]

private theorem cast_ring_hom_iff_elim {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (firstProjection S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) z = fun i => z (.inl i) :=
    arithmetic_action_identity_s_identity Sum.inl _ (by simp [projLeftMatrix]) (by simp +contextual [projLeftMatrix])
  simp only [spec_iff_top, key]

private def matrixLatticeSystemsAndDegrees [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def matrixSubTopSumPermData [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem injective_matrix_sub_top_sum_perm_data [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (matrixLatticeSystemsAndDegrees t).mulVec := by
  intro x y h
  funext i
  simpa [matrixLatticeSystemsAndDegrees, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem injective_matrix_lattice_systems_and_degrees [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (matrixSubTopSumPermData t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [matrixSubTopSumPermData, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [matrixSubTopSumPermData, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem int_matrix_cast_one [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem arithmetic_action_eq_elim_sub_top_sum_perm_data [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (matrixLatticeSystemsAndDegrees t)) x = Sum.elim (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x) x := by
  rw [matrixLatticeSystemsAndDegrees, intMatrixCast, Matrix.fromRows_map, arithmetic_action_eq_elim, ← intMatrixCast, ← intMatrixCast, int_matrix_cast_one, arithmetic_action_eq_eval]

private theorem arithmetic_action_eq_elim_lattice_systems_and_degrees [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (matrixSubTopSumPermData t)) x =
      Sum.elim (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : intMatrixCast ℚ (matrixSubTopSumPermData t) = Matrix.fromBlocks (intMatrixCast ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [matrixSubTopSumPermData, Matrix.one_apply]
  rw [e, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_neg, arithmetic_action_eq_eval, arithmetic_action_eq_eval, arithmetic_action_eq_zero, add_zero, sub_eq_add_neg]

private theorem elim_eq_eval_distinct [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    firstProjection (rationalImage (matrixLatticeSystemsAndDegrees t) S) = rationalImage t S := by
  refine a_eq_b fun y => ?_
  rw [cast_ring_hom_iff_elim]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, arithmetic_action_eq_elim_sub_top_sum_perm_data]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [arithmetic_action_eq_elim_sub_top_sum_perm_data, e]; rfl⟩⟩

private theorem flat_eq_submodule_system [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (rationalImage (matrixSubTopSumPermData t) (directSumSubspace S S')) = S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) S' := by
  refine a_eq_b fun x => ?_
  rw [flat_iff_elim, iff_iff, submodule_system_iff_arithmetic_action, spec_iff_top]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [arithmetic_action_eq_elim_lattice_systems_and_degrees] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [arithmetic_action_eq_elim_lattice_systems_and_degrees]
    simp

private theorem eval_distinct_identity_sub_top_sum_perm_data [DecidableEq ι] (S S' : A.M.Sub ι) :
    rationalImage (Matrix.fromCols 1 1) (directSumSubspace S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [intMatrixCast, Matrix.fromCols_map, arithmetic_action_from_cols, ← intMatrixCast, int_matrix_cast_one, arithmetic_action_eq_eval, arithmetic_action_eq_eval]
  refine a_eq_b fun x => ?_
  rw [add_iff_s_identity, spec_iff_top]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem exists_integer_matrix_scale (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure SubTopSumPermData (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (directSumSubspace S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (reindexSubspace e S)
  evalDistinct : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (rationalImage g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  elimSubHI : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (firstProjection S)

namespace SubTopSumPermData
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : SubTopSumPermData Q)
include hQ

theorem flat_perm [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [s_identity_lattice_systems_and_degrees (ArithmeticGaussianGeometry.flat _) S] at this

theorem eval_distinct_matrix (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.evalDistinct (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.flat_perm ⊥)
  rwa [ArithmeticGaussianGeometry.rationalImage, SubmoduleSystem.Sub.sub_eq_bot_submodule_system] at this

theorem sub_iff_of_true (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : ArithmeticGaussianGeometry.reindexSubspace e (⊤ : A.M.Sub ι) = ⊤ := a_eq_b fun x => iff_of_true (iff_sub.2 (x_mem_sub _)) (x_mem_sub x)
  exact e' ▸ hQ.perm e h

theorem cone_in_proof_systems_of_submodules (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @sub_iff_of_true _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.flat_perm ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [directSumSubspace, sub_eq_top_order_on_submodules] at this
  exact hQ.sub_iff_of_true (Equiv.optionEquivSumPUnit α).symm this

theorem eval_distinct_sub_top_sum_perm_data (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (ArithmeticGaussianGeometry.rationalImage t S) := by
  classical
  exact elim_eq_eval_distinct t S ▸ hQ.elimSubHI (hQ.evalDistinct _ (injective_matrix_sub_top_sum_perm_data t) h)

theorem submodule_system_sub_sub_top_sum_perm_data (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) S') := by
  classical
  exact flat_eq_submodule_system t S S' ▸ hQ.flat (hQ.evalDistinct _ (injective_matrix_lattice_systems_and_degrees t) (hQ.sum h h'))

theorem gen_bot {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.eval_distinct_matrix ι
  | inf _ _ h h' =>
    have := hQ.submodule_system_sub_sub_top_sum_perm_data 1 h h'
    rwa [int_matrix_cast_one, comap_one] at this
  | sup _ _ h h' =>
    rw [← eval_distinct_identity_sub_top_sum_perm_data]
    exact hQ.eval_distinct_sub_top_sum_perm_data _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_integer_matrix_scale t
    rw [smul_mem_map_smul_eq hc]
    exact hQ.eval_distinct_sub_top_sum_perm_data t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_integer_matrix_scale t
    have := hQ.submodule_system_sub_sub_top_sum_perm_data t' (hQ.cone_in_proof_systems_of_submodules _) h
    rwa [top_inf_eq, ← comap_smul_of_is_unit hc] at this
end SubTopSumPermData

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
