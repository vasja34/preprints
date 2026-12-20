-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u
variable {R : Type} [CommRing R] {A B : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

omit [Fintype κ] in
theorem matrix_iff_gen_direct_sum_submodules [DecidableEq κ] {t : Matrix κ ι R} : ValuationSubringFintyCondition t ↔ ∃ s : Matrix ι κ R, t * s = 1 := by
  refine exists_congr fun s => ?_
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun j j' => ?_
  rw [Matrix.one_apply]
  congr!

omit [Fintype κ] in
theorem matrix_in_proof_gen_direct_sum_submodules {f : κ → ι} (hf : Function.Injective f) : ValuationSubringFintyCondition (matrixKroneckerMatrices R f) := by
  classical
  exact ⟨(matrixKroneckerMatrices R f).transpose, fun j j' => by rw [matrix_eq_one_filtration_heights hf, Matrix.one_apply]⟩

theorem matrix_from_cols [DecidableEq κ] (t : Matrix κ ι R) : ValuationSubringFintyCondition (Matrix.fromCols t (1 : Matrix κ κ R)) :=
  matrix_iff_gen_direct_sum_submodules.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩

theorem SubmoduleSystem.Sub.matrix_iff_eq {M : SubmoduleSystem.{u} R} {t : Matrix κ ι R} (h : ValuationSubringFintyCondition t) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  classical
  obtain ⟨s, hs⟩ := matrix_iff_gen_direct_sum_submodules.1 h
  exact pow_eq_obj hs U

namespace GenDirectSumSubmodulesMatrixSubCases

def genDirectSumSubmodules (f : A → B) : ∀ {ι : Type} [Fintype ι], GenDirectSumSubmodulesMatrixSubCases R A ι → GenDirectSumSubmodulesMatrixSubCases R B ι
  | _, _, .gen a => .gen (f a)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.specialize_direct_sum _ _ _ _ _ _ _ e e' => .specialize_direct_sum (e.genDirectSumSubmodules f) (e'.genDirectSumSubmodules f)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.map _ _ _ _ _ _ _ t h e => .map t h (e.genDirectSumSubmodules f)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.elimFromRows _ _ _ _ _ _ _ t e e' => .elimFromRows t (e.genDirectSumSubmodules f) (e'.genDirectSumSubmodules f)

variable {M : SubmoduleSystem.{u} R}

theorem eval_identity_function (f : A → B) (U : B → M.Sub Unit) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : (e.genDirectSumSubmodules f).eval U = e.eval (U ∘ f) := by
  induction e with
  | gen a => rfl
  | specialize_direct_sum e e' ih ih' => simp only [genDirectSumSubmodules, eval, ih, ih']
  | map t h e ih => simp only [genDirectSumSubmodules, eval, ih]
  | elimFromRows t e e' ih ih' => simp only [genDirectSumSubmodules, eval, ih, ih']

theorem eval_bound_in_proof_gen_direct_sum_submodules {U V : A → M.Sub Unit} (h : ∀ a, U a ≤ V a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval U ≤ e.eval V := by
  induction e with
  | gen a => exact h a
  | specialize_direct_sum e e' ih ih' => exact direct_sum_submodules_bound ih ih'
  | map t _ e ih => exact mono_identity t ih
  | elimFromRows t e e' ih ih' => exact inf_le_inf ih (monotone_setoid t ih')

theorem eval_identity_gen_direct_sum_submodules (V : M.Sub Unit) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval (fun _ => V) = V.pow ι := by
  induction e with
  | gen a => exact (n_identity V).symm
  | specialize_direct_sum e e' ih ih' => rw [eval, ih, ih', direct_sum_submodules_identity_rel_bound]
  | map t h e ih => rw [eval, ih, matrix_iff_eq h]
  | elimFromRows t e e' ih ih' => rw [eval, ih, ih', inf_eq_left.2 (comap_submodule_iff.1 (arithmetic_action_sum_mem_le t V))]

theorem induction_empty_option_of_equiv (a : A) (ι : Type) [Fintype ι] : Nonempty (GenDirectSumSubmodulesMatrixSubCases R A ι) := by
  refine Fintype.induction_empty_option (P := fun ι _ => Nonempty (GenDirectSumSubmodulesMatrixSubCases R A ι)) ?_ ?_ ?_ ι
  · intro α β _ e ⟨x⟩
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact ⟨x.map _ (matrix_in_proof_gen_direct_sum_submodules e.symm.injective)⟩
  · exact ⟨(GenDirectSumSubmodulesMatrixSubCases.gen a).map _ (matrix_in_proof_gen_direct_sum_submodules (f := PEmpty.elim) fun x => x.elim)⟩
  · intro α _ ⟨x⟩
    exact ⟨(x.specialize_direct_sum (.gen a)).map _ (matrix_in_proof_gen_direct_sum_submodules (Equiv.optionEquivSumPUnit.{0} α).injective)⟩

theorem eval_identity_tagged_functional_realization (a : A) (ι : Type) [Fintype ι] :
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = (U a).pow ι := by
  obtain ⟨e⟩ := induction_empty_option_of_equiv (R := R) a ι
  exact ⟨e.genDirectSumSubmodules fun _ => a, fun M U => by rw [eval_identity_function]; exact eval_identity_gen_direct_sum_submodules (U a) e⟩

theorem sub_le_rel_gen_direct_sum_submodules (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : ∃ l : List A, ∀ (M : MeasuredSubmoduleSystem.{u} R) (U V : A → M.toSubmoduleSystem.Sub Unit),
    M.rel (e.eval U) (e.eval V) ≤ (l.map fun a => M.rel (U a) (V a)).sum := by
  induction e with
  | gen a => exact ⟨[a], fun M U V => by simp [eval]⟩
  | specialize_direct_sum e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append, eval, eval, M.rel_identity_filtration_heights]
    exact add_le_add (h M U V) (h' M U V)
  | map t _ e ih =>
    obtain ⟨l, h⟩ := ih
    exact ⟨l, fun M U V => (M.rel_bound_finite_mass_submodule_system t _ _).trans (h M U V)⟩
  | elimFromRows t e e' ih ih' =>
    obtain ⟨l, h⟩ := ih
    obtain ⟨l', h'⟩ := ih'
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    exact (M.rel_bound_tagged_functional_realization _ _ _ _).trans (add_le_add (h M U V) ((M.rel_bound_rel_identity t _ _).trans (h' M U V)))

variable {M : MeasuredSubmoduleSystem.{u} R}

theorem rel_distinct_gen_direct_sum_submodules {U V : A → M.toSubmoduleSystem.Sub Unit} (h : ∀ a, M.rel (U a) (V a) ≠ ∞) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    M.rel (e.eval U) (e.eval V) ≠ ∞ := by
  obtain ⟨l, hl⟩ := e.sub_le_rel_gen_direct_sum_submodules
  refine ne_top_of_le_ne_top ?_ (hl M U V)
  clear hl
  induction l with
  | nil => simp
  | cons a l ih => simpa using ⟨h a, ih⟩

theorem eval_gt_gen_direct_sum_submodules {α : Type} {l : Filter α} {U V : α → A → M.toSubmoduleSystem.Sub Unit}
    (h : ∀ a, M.CondSuccCondition l (fun x => U x a) fun x => V x a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    M.CondSuccCondition l (fun x => e.eval (U x)) fun x => e.eval (V x) := by
  obtain ⟨s, hs⟩ := e.sub_le_rel_gen_direct_sum_submodules
  refine .tendsto_of_tendsto_of_tendsto_of_le_of_le_rel_inf_comm ?_ (.of_forall fun x => hs M (U x) (V x))
  simpa using tendsto_list_sum s fun a _ => h a

theorem eval_bound_in_proof_tagged_functional_realization {M : SubmoduleSystem.{u} R} {α : Type} {l : Filter α} {V : α → M.Sub Unit}
    {U : α → A → M.Sub Unit} (h : ∀ a, ∀ᶠ x in l, V x ≤ U x a) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∀ᶠ x in l, (V x).pow ι ≤ e.eval (U x) := by
  induction e with
  | gen a => exact (h a).mono fun x hx => (n_identity _).trans_le hx
  | specialize_direct_sum e e' ih ih' => exact (ih.and ih').mono fun x hx => (direct_sum_submodules_identity_rel_bound _).trans_le (direct_sum_submodules_bound hx.1 hx.2)
  | map t ht e ih => exact ih.mono fun x hx => (matrix_iff_eq ht _).symm.trans_le (mono_identity t hx)
  | elimFromRows t e e' ih ih' =>
    exact (ih.and ih').mono fun x hx => le_inf hx.1 ((comap_submodule_iff.1 (arithmetic_action_sum_mem_le t _)).trans (monotone_setoid t hx.2))
end GenDirectSumSubmodulesMatrixSubCases

theorem MeasuredSubmoduleSystem.rel_identity_gen_direct_sum_submodules (M : MeasuredSubmoduleSystem.{u} R) {μ : Type} [Fintype μ] {k : Matrix μ ι R} {p : Matrix κ ι R}
    (h : ValuationSubringFintyCondition (Matrix.fromRows k p)) {P : M.toSubmoduleSystem.Sub ι} {V : M.toSubmoduleSystem.Sub Unit} (hV : V.pow ι ≤ P) :
    M.rel (P.map (Matrix.fromRows k p)) (V.pow _) =
      M.rel (P.map k) (V.pow μ) + M.rel ((P ⊓ Sub.comap k ⊥).map p) (V.pow κ) := by
  classical
  have hle : V.pow (μ ⊕ κ) ≤ P.map (Matrix.fromRows k p) := (matrix_iff_eq h V).symm.trans_le (mono_identity _ hV)
  have hfst : (P.map (Matrix.fromRows k p)).map (matrixKroneckerMatrices R Sum.inl) = P.map k := by
    rw [Sub.h_identity, matrix_eq_submatrix]; rfl
  have hkerImpl : P.map (Matrix.fromRows k p) ⊓ Sub.comap (matrixKroneckerMatrices R Sum.inl) ⊥ =
      ((P ⊓ Sub.comap k ⊥).map p).map (Matrix.fromRows 0 1) := by
    rw [← map_inf_comap, Sub.comap_eq_v, matrix_eq_submatrix, Sub.h_identity, Matrix.fromRows_mul, Matrix.zero_mul,
      Matrix.one_mul]
    refine a_eq_b fun y => exists_congr fun x => and_congr_right fun hx => ?_
    rw [arithmetic_action_eq_elim, arithmetic_action_eq_elim, arithmetic_action_eq_zero, show arithmeticAction M.W k x = 0 from hx.2]
  have hsplit : Matrix.fromCols (0 : Matrix κ μ R) (1 : Matrix κ κ R) *
      Matrix.fromRows (0 : Matrix μ κ R) (1 : Matrix κ κ R) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  rw [M.rel_identity_enn_real (matrixKroneckerMatrices R Sum.inl) hle, hfst, matrix_iff_eq (matrix_in_proof_gen_direct_sum_submodules Sum.inl_injective), hkerImpl,
    M.rel_map_comap (Matrix.fromRows 0 1), comap_submodule_identity_rel_bound hsplit]

end ArithmeticProofFramework
