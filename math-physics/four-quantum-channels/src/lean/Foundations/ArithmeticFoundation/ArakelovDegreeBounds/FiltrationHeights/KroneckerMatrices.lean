-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

open Classical in
def matrixKroneckerMatrices (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem matrix_identity_kronecker_matrices {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (matrixKroneckerMatrices R f).map φ = matrixKroneckerMatrices S f := by
  ext k i; simp only [matrixKroneckerMatrices, Matrix.map_apply]; split_ifs <;> simp
theorem matrix_eq_submatrix {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    matrixKroneckerMatrices R f * t = t.submatrix f id := by
  classical
  ext k m; simp [matrixKroneckerMatrices, Matrix.mul_apply]
theorem matrix_eq_one_filtration_heights {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : matrixKroneckerMatrices R f * (matrixKroneckerMatrices R f).transpose = 1 := by
  ext k m; simp [matrix_eq_submatrix, matrixKroneckerMatrices, Matrix.one_apply, hf.eq_iff]
theorem matrix_eq_one_decidable_eq (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (matrixKroneckerMatrices R fun i : ι => (i, j)).transpose * matrixKroneckerMatrices R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, matrixKroneckerMatrices, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem matrix_eq_one_kronecker_matrices (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (matrixKroneckerMatrices R fun _ : Unit => j).transpose * matrixKroneckerMatrices R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixKroneckerMatrices, Matrix.one_apply, @eq_comm _ i']

section Action
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem arithmetic_action_identity_kronecker_matrices (f : κ → ι) (x : ι → W) : arithmeticAction W (matrixKroneckerMatrices R f) x = fun k => x (f k) := by
  classical
  funext k; simp [arithmetic_action_eq_sum, matrixKroneckerMatrices]
end Action

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem inf_iff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, iff_iff, ih]

theorem comap_submodule_le_b (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t ≤ B := comap_submodule_iff_s_identity.2 le_rfl
theorem a_le_comap_submodule (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap t := comap_submodule_iff_s_identity.1 le_rfl
theorem le_inf_inf_le_left_le (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (mono_identity t inf_le_left) (mono_identity t inf_le_right)
theorem matrix_le_s (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [act_identity, map_smul]⟩
theorem comap_submodule_eq_bot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => sub_iff_s_identity.2 <| by
    rw [← arithmetic_action_eq_eval (R := R) x, ← h, arithmetic_action_identity, sub_iff_s_identity.1 (submodule_system_iff_arithmetic_action.1 hx), LinearMap.map_zero]
theorem sub_eq_top_kronecker_matrices [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨arithmeticAction M.W s y, x_mem_sub _, by rw [← arithmetic_action_identity, h, arithmetic_action_eq_eval]⟩
theorem comap_submodule_identity_kronecker_matrices [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap (1 - t * s) ⊥ ⊓ A.comap s := by
  refine a_eq_b fun y => ?_
  simp only [spec_iff_top, iff_iff, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_identity_matrix_action_and_direct_sum_submodule, arithmetic_action_eq_eval, arithmetic_action_identity, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← arithmetic_action_identity s, h, arithmetic_action_eq_eval]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem comap_submodule_iff_kronecker_matrices {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap (matrixKroneckerMatrices R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [submodule_system_iff_arithmetic_action, arithmetic_action_identity_kronecker_matrices]

theorem arithmetic_action_sum_mem_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine aeval_mem_submodule_fix_sub.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmetic_action_eq_sum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (aeval_mem_submodule_fix_sub.1 hx i)
theorem pow_eq_obj [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (arithmetic_action_sum_mem_le t U) <| by
    rw [← matrix_eq_s (pow κ U), ← h, ← h_identity]
    exact mono_identity t (arithmetic_action_sum_mem_le s U)
theorem n_identity (U : M.Sub Unit) : pow Unit U = U :=
  a_eq_b fun x => by rw [aeval_mem_submodule_fix_sub]; exact ⟨fun h => h (), fun h _ => h⟩
theorem direct_sum_map_blocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.directSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).directSum (A'.map t') := by
  refine a_eq_b fun y => ?_
  simp only [spec_iff_top, direct_sum_submodules_iff_inl, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem direct_sum_submodules_identity {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.directSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine a_eq_b fun y => ?_
  simp only [spec_iff_top, direct_sum_submodules_iff_inl, add_iff_s_identity, arithmetic_action_from_cols]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem product_submodules_eq_univ {J : Type} [Fintype J] (A : J → M.Sub ι) :
    pi A = Finset.univ.inf fun j => (A j).comap (matrixKroneckerMatrices R fun i => (i, j)) :=
  a_eq_b fun x => by simp only [submodule_system_iff, inf_iff, submodule_system_iff_arithmetic_action, Finset.mem_univ, forall_true_left, arithmetic_action_identity_kronecker_matrices]
theorem univ_le_b [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, arithmeticAction M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, arithmeticAction M.W (I j) (arithmeticAction M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [arithmetic_action_eq_zero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, arithmetic_action_identity_submodule_system, arithmetic_action_identity, ih]
  rw [← arithmetic_action_eq_eval (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, inf_iff.1 hx j hj, rfl⟩
theorem matrix_le_product_submodules {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (matrixKroneckerMatrices R fun i => (i, j)).transpose ≤ pi A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine submodule_system_iff.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [arithmetic_action_eq_sum, matrixKroneckerMatrices, h] using hx
  · simp only [arithmetic_action_eq_sum, matrixKroneckerMatrices, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem matrix_le_univ (U : ι → M.Sub Unit) (j : ι) : (U j).map (matrixKroneckerMatrices R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap (matrixKroneckerMatrices R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine inf_iff.2 fun j' _ => comap_submodule_iff_kronecker_matrices.2 ?_
  by_cases h : j' = j
  · simpa [arithmetic_action_eq_sum, matrixKroneckerMatrices, h] using hx
  · simp only [arithmetic_action_eq_sum, matrixKroneckerMatrices, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end SubmoduleSystem.Sub

end ArithmeticProofFramework
