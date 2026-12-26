-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import ArithmeticFoundation.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsOfRelativeSize

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub Matrix
universe u

section Calculus
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ ι' κ' : Type}

theorem t_identity_from_rows_from_cols (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := by ext; simp
theorem int_matrix_cast_one [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem int_matrix_cast_zero : intMatrixCast R (0 : Matrix κ ι ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
theorem sel_identity_sel_eq (t : Matrix κ ι ℤ) : intMatrixCast R (-t) = -intMatrixCast R t := by ext; simp
theorem sel_identity_from_rows_from_cols (f : κ → ι) : intMatrixCast R (selImpl ℤ f) = selImpl R f := mul_vec_lin_in_proof_matrix_action_and_direct_sum (Int.castRingHom R) f
theorem mul_identity_from_rows_from_cols [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem from_rows_identity_from_rows_from_cols (s : Matrix κ ι ℤ) (t : Matrix μ ι ℤ) :
    intMatrixCast R (fromRows s t) = fromRows (intMatrixCast R s) (intMatrixCast R t) := fromRows_map ..
theorem int_matrix_cast_from_cols (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (fromCols s t) = fromCols (intMatrixCast R s) (intMatrixCast R t) := fromCols_map ..
theorem from_blocks_identity_from_rows_from_cols (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (fromBlocks s 0 0 t) = fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  rw [intMatrixCast, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, Matrix.map_zero _ Int.cast_zero]
theorem exists_integer_matrix_scale [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intMatrixCast ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem ker_from_rows (s : Matrix κ ι R) (t : Matrix μ ι R) :
    comap (fromRows s t) (⊥ : M.Sub (κ ⊕ μ)) = comap s ⊥ ⊓ comap t ⊥ :=
  a_eq_b fun x => by simp [arithmetic_action_eq_elim, funext_iff]

theorem sup_le_le (v : Matrix ι κ R) {U : κ → M.Sub Unit} {V : M.Sub Unit} (h : ∀ i, U i ≤ V) :
    isUnitGtElim v U ≤ V.pow ι :=
  Finset.sup_le fun i _ => (mono_identity _ ((h i).trans (n_identity V).ge)).trans (arithmetic_action_sum_mem_le _ V)

theorem matrix_eq_inl (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromCols v v') (Sum.elim U U') = isUnitGtElim v U ⊔ isUnitGtElim v' U' := by
  refine eq_of_forall_ge_iff fun B => ?_
  simp only [isUnitGtElim, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall, sup_le_iff]
  rfl

theorem from_blocks_eq_direct_sum_submodules_from_rows_from_cols (v : Matrix ι κ R) (v' : Matrix ι' κ' R) (U : κ → M.Sub Unit) (U' : κ' → M.Sub Unit) :
    isUnitGtElim (fromBlocks v 0 0 v') (Sum.elim U U') = (isUnitGtElim v U).directSum (isUnitGtElim v' U') := by
  classical
  have e : (1 : Matrix (ι ⊕ ι') (ι ⊕ ι') R) = fromCols (fromRows 1 0) (fromRows 0 1) := by
    rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rw [← Sub.matrix_eq_s (Sub.directSum _ _), e, direct_sum_submodules_identity, algebra_map_mem_submodule_general_position, algebra_map_mem_submodule_general_position, ← matrix_eq_inl, fromRows_mul, fromRows_mul,
    fromCols_fromRows_eq_fromBlocks]
  simp only [Matrix.one_mul, Matrix.zero_mul]

theorem sub_eq_sel (U : κ → M.Sub Unit) : Sub.pi U = isUnitGtElim (selImpl R Prod.snd) U := by
  classical
  have e : (fun j p : Unit × κ => selImpl R Prod.snd j p.2) = (1 : Matrix (Unit × κ) (Unit × κ) R) := by
    ext j p
    simp [selImpl, Matrix.one_apply, Prod.ext_iff, eq_comm]
  rw [sub_identity_lattice_systems_and_degrees, e, Sub.matrix_eq_s]

theorem direct_sum_submodules_eq_comap_from_rows_from_cols (X : M.Sub ι) (X' : M.Sub ι') (k : Matrix κ ι R) (k' : Matrix κ' ι' R) (p : Matrix μ ι R)
    (p' : Matrix μ ι' R) :
    (X.directSum X' ⊓ comap (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) ⊥).map (fromCols p 0) =
      (X ⊓ comap k ⊥).map p ⊓ (X' ⊓ comap k' ⊥).map p' := by
  refine a_eq_b fun y => ?_
  have elim : ∀ (a : κ → M.W) (b : κ' → M.W), Sum.elim a b = 0 ↔ a = 0 ∧ b = 0 := fun a b => by simp [funext_iff]
  simp only [ker_from_rows, spec_iff_top, iff_iff, direct_sum_submodules_iff_inl, submodule_system_iff_arithmetic_action, sub_iff_s_identity, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_from_cols, arithmetic_action_eq_zero,
    arithmetic_action_neg, add_zero, zero_add, add_neg_eq_zero, elim]
  constructor
  · rintro ⟨x, ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, ⟨h, hk⟩, rfl⟩, _, ⟨h', hk'⟩, e.symm⟩
  · rintro ⟨⟨x, ⟨h, hk⟩, rfl⟩, x', ⟨h', hk'⟩, e⟩
    exact ⟨Sum.elim x x', ⟨⟨h, h'⟩, ⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Calculus

structure PosSubmoduleEquivTendstoLocallyData (A ι : Type) : Type 1 where
  (ρ κ μ : Type)
  [finiteIndexFromRowsFromCols : Fintype ρ]
  [keyFromRowsFromCols : Fintype κ]
  [fromRowsFromRowsFromCols : Fintype μ]
  v : Matrix ρ κ ℤ
  a : κ → A
  k : Matrix μ ρ ℤ
  p : Matrix ι ρ ℤ
attribute [instance] PosSubmoduleEquivTendstoLocallyData.finiteIndexFromRowsFromCols PosSubmoduleEquivTendstoLocallyData.keyFromRowsFromCols PosSubmoduleEquivTendstoLocallyData.fromRowsFromRowsFromCols

namespace PosSubmoduleEquivTendstoLocallyData
variable {A ι κ : Type} [Fintype ι] [Fintype κ] {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}

def eval (d : PosSubmoduleEquivTendstoLocallyData A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  (isUnitGtElim (intMatrixCast R d.v) (fun i => U (d.a i)) ⊓ comap (intMatrixCast R d.k) ⊥).map (intMatrixCast R d.p)

def gen (a : A) : PosSubmoduleEquivTendstoLocallyData A Unit := ⟨Unit, Unit, Unit, 1, fun _ => a, 0, 1⟩
def map (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : PosSubmoduleEquivTendstoLocallyData A κ := ⟨d.ρ, d.κ, d.μ, d.v, d.a, d.k, t * d.p⟩
def degreeOfLeN (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : PosSubmoduleEquivTendstoLocallyData A ι :=
  ⟨d.ρ ⊕ d'.ρ, d.κ ⊕ d'.κ, (d.μ ⊕ d'.μ) ⊕ ι, fromBlocks d.v 0 0 d'.v, Sum.elim d.a d'.a,
    fromRows (fromBlocks d.k 0 0 d'.k) (fromCols d.p (-d'.p)), fromCols d.p 0⟩

variable (U : A → M.Sub Unit)

theorem gen_identity_from_rows_from_cols (a : A) : (gen a).eval U = U a := by
  change (isUnitGtElim (intMatrixCast R (1 : Matrix Unit Unit ℤ)) (fun _ => U a) ⊓ comap (intMatrixCast R (0 : Matrix Unit Unit ℤ)) ⊥).map
    (intMatrixCast R (1 : Matrix Unit Unit ℤ)) = U a
  rw [int_matrix_cast_one, int_matrix_cast_zero, comap_submodule_eq_top, inf_top_eq, Sub.matrix_eq_s, isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
  exact Sub.matrix_eq_s _

theorem eval_identity_from_rows_from_cols (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : (d.map t).eval U = (d.eval U).map (intMatrixCast R t) := by
  rw [eval, eval, Sub.h_identity, ← mul_identity_from_rows_from_cols]; rfl

theorem eval_identity_pos_submodule_equiv_tendsto_locally_data (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : (d.degreeOfLeN d').eval U = d.eval U ⊓ d'.eval U := by
  have e : (fun i => U (Sum.elim d.a d'.a i)) = Sum.elim (fun i => U (d.a i)) fun i => U (d'.a i) := by
    funext i; cases i <;> rfl
  rw [eval, eval, eval, ← direct_sum_submodules_eq_comap_from_rows_from_cols, ← from_blocks_eq_direct_sum_submodules_from_rows_from_cols, ← e, ← from_blocks_identity_from_rows_from_cols, ← from_blocks_identity_from_rows_from_cols, ← sel_identity_sel_eq,
    ← int_matrix_cast_from_cols, ← from_rows_identity_from_rows_from_cols, ← int_matrix_cast_zero, ← int_matrix_cast_from_cols]
  rfl

theorem eval_eq_x {M : SubmoduleSystem.{u} ℚ} {U : A → M.Sub Unit} (top : ∃ a, U a = ⊤) {S : M.Sub ι}
    (h : GeneratedBy (Set.range U) ι S) : ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S := by
  obtain ⟨n, m, W, k, p, hW, rfl⟩ := h.sub_eq_submodule_system
  choose a ha using fun j => show ∃ a, U a = W j from (hW j).elim id fun e => e ▸ top
  obtain ⟨c, k', hc, rfl⟩ := exists_integer_matrix_scale k
  obtain ⟨c', p', hc', rfl⟩ := exists_integer_matrix_scale p
  refine ⟨⟨Unit × Fin n, Fin n, Fin m, selImpl ℤ Prod.snd, a, k', p'⟩, ?_⟩
  rw [smul_mem_map_smul_eq hc', comap_smul_of_is_unit hc, sub_eq_sel, ← funext ha, ← sel_identity_from_rows_from_cols (R := ℚ)]
  rfl

theorem exists_matrix_sub {M : FiniteMassSubmoduleSystem.{u} R} (U : A → M.Sub Unit) (d : PosSubmoduleEquivTendstoLocallyData A ι) : FiniteMassSubmoduleSystem.rank (M := M) (d.eval U) =
    FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (intMatrixCast R (fromRows d.k d.p * d.v)) fun i => U (d.a i)) -
      FiniteMassSubmoduleSystem.rank (M := M) (isUnitGtElim (intMatrixCast R (d.k * d.v)) fun i => U (d.a i)) := by
  set X : M.Sub d.ρ := isUnitGtElim (intMatrixCast R d.v) fun i => U (d.a i)
  have h₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast R d.k) X
  have h₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast R (fromRows d.k d.p)) X
  have h₃ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast R d.p) (X ⊓ comap (intMatrixCast R d.k) ⊥)
  rw [inf_assoc, ← ker_from_rows, ← from_rows_identity_from_rows_from_cols] at h₃
  rw [mul_identity_from_rows_from_cols, mul_identity_from_rows_from_cols, ← algebra_map_mem_submodule_general_position, ← algebra_map_mem_submodule_general_position, eval]
  linarith
end PosSubmoduleEquivTendstoLocallyData

end InfAssocFromRowsTheory
end ArithmeticProofFramework
