-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.Length
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.DirectSumSubmodules

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

universe u

abbrev intMatrixCast (R : Type) [CommRing R] {ι κ : Type} (t : Matrix κ ι ℤ) : Matrix κ ι R := t.map (↑)

def ValuationSubringFintyCondition {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ R) : Prop :=
  ∃ s : Matrix κ ρ R, ∀ j j', (v * s) j j' = open Classical in if j = j' then 1 else 0

private theorem matrix_iff_general_position {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ R} :
    ValuationSubringFintyCondition v ↔ ∃ s : Matrix κ ρ R, v * s = 1 :=
  exists_congr fun s => by simp only [← Matrix.ext_iff, Matrix.one_apply]; congr!

private theorem surjective_iff_general_position {R : Type} [CommRing R] {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ R} : ValuationSubringFintyCondition v ↔ Function.Surjective (arithmeticAction R v) := by
  classical
  exact matrix_iff_general_position.trans Matrix.mulVec_surjective_iff_exists_right_inverse.symm

private theorem ValuationSubringFintyCondition.det_ne_zero_trunc_comap_eq {R : Type} [CommRing R] {ρ κ : Type} [Fintype κ] {t : Matrix ρ (Unit × κ) R}
    (h : ValuationSubringFintyCondition t) : ValuationSubringFintyCondition (Matrix.of fun r j => t r ((), j)) :=
  let ⟨s, hs⟩ := h
  ⟨Matrix.of fun j r => s ((), j) r, fun r r' => by simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'⟩

private theorem ValuationSubringFintyCondition.log_height_le_finrank_general_position {R : Type} [CommRing R] {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
    {k : Matrix ρ κ R} {p : Matrix ρ' κ R} (h : ValuationSubringFintyCondition (Matrix.fromRows k p)) : ValuationSubringFintyCondition k :=
  surjective_iff_general_position.2 fun y =>
    let ⟨x, hx⟩ := surjective_iff_general_position.1 h (Sum.elim y 0)
    ⟨x, (Sum.elim_eq_iff.1 ((arithmetic_action_eq_elim k p x).symm.trans hx)).1⟩

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R}

def Sub.isUnitGtElim {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : M.Sub ρ :=
  Finset.univ.sup fun i => Sub.columnImage (fun j => v j i) (U i)

theorem Sub.sub_identity_lattice_systems_and_degrees {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    Sub.isUnitGtElim v U = (Sub.pi U).map fun j (p : Unit × κ) => v j p.2 :=
  Subtype.ext (((Sub.sup_identity_order_on_submodules ..).trans (Finset.sup_univ_eq_iSup _)).trans (RelAddEdistTheory.submodule_system_identity_length v U))
theorem Sub.algebra_map_mem_submodule_general_position {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ R)
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) : (Sub.isUnitGtElim v U).map p = Sub.isUnitGtElim (p * v) U := by
  rw [Sub.sub_identity_lattice_systems_and_degrees, Sub.sub_identity_lattice_systems_and_degrees]
  exact Sub.h_identity ..
private theorem Sub.sub_identity_general_position {ρ κ : Type} [Fintype ρ] [Fintype κ] (t : Matrix ρ (Unit × κ) R)
    (U : κ → M.Sub Unit) : (Sub.pi U).map t = Sub.isUnitGtElim (Matrix.of fun r j => t r ((), j)) U :=
  (Sub.sub_identity_lattice_systems_and_degrees (Matrix.of fun r j => t r ((), j)) U).symm
end SubmoduleSystem

theorem FiniteMassSubmoduleSystem.submodule_system_identity_general_position {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    (SubmoduleSystem.Sub.isUnitGtElim v U : M.Sub ρ) = ⨆ i, SubmoduleSystem.Sub.columnImage (fun j => v j i) (U i) :=
  Finset.sup_univ_eq_iSup (β := M.Sub ρ) _

inductive SubmoduleEval (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : SubmoduleEval R A Unit
  | bot (ι : Type) [Fintype ι] : SubmoduleEval R A ι
  | inf {ι : Type} [Fintype ι] (w w' : SubmoduleEval R A ι) : SubmoduleEval R A ι
  | sup {ι : Type} [Fintype ι] (w w' : SubmoduleEval R A ι) : SubmoduleEval R A ι
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleEval R A ι) : SubmoduleEval R A κ
  | comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (w : SubmoduleEval R A κ) : SubmoduleEval R A ι

inductive GenDirectSumSubmodulesMatrixSubCases (R : Type) [CommRing R] (A : Type) : ∀ (ι : Type) [Fintype ι], Type 1
  | gen (a : A) : GenDirectSumSubmodulesMatrixSubCases R A Unit
  | specialize_direct_sum {ι κ : Type} [Fintype ι] [Fintype κ] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) (e' : GenDirectSumSubmodulesMatrixSubCases R A κ) : GenDirectSumSubmodulesMatrixSubCases R A (ι ⊕ κ)
  | map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (h : ValuationSubringFintyCondition t) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : GenDirectSumSubmodulesMatrixSubCases R A κ
  | elimFromRows {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (e : GenDirectSumSubmodulesMatrixSubCases R A ι) (e' : GenDirectSumSubmodulesMatrixSubCases R A κ) :
      GenDirectSumSubmodulesMatrixSubCases R A ι

variable {R : Type} [CommRing R] {A : Type}

def SubmoduleEval.eval {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], SubmoduleEval R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @SubmoduleEval.bot _ _ _ _ _ => ⊥
  | _, _, @SubmoduleEval.inf _ _ _ _ _ w w' => w.eval U ⊓ w'.eval U
  | _, _, @SubmoduleEval.sup _ _ _ _ _ w w' => w.eval U ⊔ w'.eval U
  | _, _, @SubmoduleEval.map _ _ _ _ _ _ _ t w => (w.eval U).map t
  | _, _, @SubmoduleEval.comap _ _ _ _ _ _ _ t w => (w.eval U).comap t

def GenDirectSumSubmodulesMatrixSubCases.eval {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) : ∀ {ι : Type} [Fintype ι], GenDirectSumSubmodulesMatrixSubCases R A ι → M.Sub ι
  | _, _, .gen a => U a
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.specialize_direct_sum _ _ _ _ _ _ _ e e' => (e.eval U).directSum (e'.eval U)
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.map _ _ _ _ _ _ _ t _ e => (e.eval U).map t
  | _, _, @GenDirectSumSubmodulesMatrixSubCases.elimFromRows _ _ _ _ _ _ _ t e e' => e.eval U ⊓ (e'.eval U).comap t

theorem SubmoduleSystem.submodule_system_iff_submodule {M : SubmoduleSystem.{u} R} (U : A → M.Sub Unit) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    SubmoduleSystem.GeneratedBy (Set.range U) ι S ↔ ∃ w : SubmoduleEval R A ι, w.eval U = S := by
  constructor
  · intro h
    induction h with
    | gen hU => obtain ⟨a, rfl⟩ := hU; exact ⟨.gen a, rfl⟩
    | bot ι => exact ⟨.bot ι, rfl⟩
    | inf _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.inf w', rfl⟩
    | sup _ _ a b => obtain ⟨w, rfl⟩ := a; obtain ⟨w', rfl⟩ := b; exact ⟨w.sup w', rfl⟩
    | map t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.map t, rfl⟩
    | comap t _ a => obtain ⟨w, rfl⟩ := a; exact ⟨w.comap t, rfl⟩
  · rintro ⟨w, rfl⟩
    induction w with
    | gen a => exact .gen ⟨a, rfl⟩
    | bot ι => exact .bot ι
    | inf _ _ a b => exact a.inf b
    | sup _ _ a b => exact a.sup b
    | map t _ a => exact a.map t
    | comap t _ a => exact a.comap t

private theorem SubmoduleEval.sub_eq_eval_general_position {ι : Type} [Fintype ι] (w : SubmoduleEval R A ι) : ∃ d : FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData R (Option A) ι,
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), w.eval U = d.eval fun o => o.elim ⊤ U := by
  classical
  induction w with
  | gen a => exact ⟨.gen (some a), fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.gen_identity_from_rows_from_cols]; rfl⟩
  | bot ι => exact ⟨.numberFieldEqOne ι, fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_eq_bot]; rfl⟩
  | inf _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.elimFromRows 1 d', fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_lattice_systems_and_degrees, SubmoduleSystem.Sub.comap_one, SubmoduleEval.eval, hd, hd']⟩
  | sup _ _ a b =>
    obtain ⟨d, hd⟩ := a
    obtain ⟨d', hd'⟩ := b
    exact ⟨d.submoduleEqTop d', fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_matrix_attribute_from_cols_data, SubmoduleEval.eval, hd, hd']⟩
  | map t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨d.map t, fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_from_rows_from_cols, SubmoduleEval.eval, hd]⟩
  | comap t _ a =>
    obtain ⟨d, hd⟩ := a
    exact ⟨(FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.pow none _).elimFromRows t d, fun M U => by
      rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_lattice_systems_and_degrees, FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_direct_sum_submodules, Option.elim_none, SubmoduleSystem.Sub.sub_eq_top_left, top_inf_eq, SubmoduleEval.eval, hd]⟩

private theorem GenDirectSumSubmodulesMatrixSubCases.sub_eq_eval_general_position {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : ∃ d : FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData R A ι, d.ValuationSubringFintyCondition ∧
    ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit), e.eval U = d.eval U := by
  induction e with
  | gen a => exact ⟨.gen a, FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.gen_in_proof_direct_sum_submodules a, fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.gen_identity_from_rows_from_cols]; rfl⟩
  | specialize_direct_sum _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.specialize_direct_sum d', h.specialize_direct_sum h', fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.direct_sum_submodules_eq_eval, GenDirectSumSubmodulesMatrixSubCases.eval, hd, hd']⟩
  | map t ht _ a =>
    obtain ⟨d, h, hd⟩ := a
    exact ⟨d.map t, h.map (surjective_iff_general_position.1 ht), fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_from_rows_from_cols, GenDirectSumSubmodulesMatrixSubCases.eval, hd]⟩
  | elimFromRows t _ _ a b =>
    obtain ⟨d, h, hd⟩ := a
    obtain ⟨d', h', hd'⟩ := b
    exact ⟨d.elimFromRows t d', h.elim_from_rows t h', fun M U => by rw [FromRowsMulFromColsEvalTheory.MatrixAttributeFromColsData.eval_identity_lattice_systems_and_degrees, GenDirectSumSubmodulesMatrixSubCases.eval, hd, hd']⟩

theorem SubmoduleEval.sub_eq_submodule_system {ι : Type} [Fintype ι] (w : SubmoduleEval R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
        w.eval U = (SubmoduleSystem.Sub.pi (fun j => (a j).elim ⊤ U) ⊓ SubmoduleSystem.Sub.comap k ⊥).map p :=
  let ⟨d, hd⟩ := w.sub_eq_eval_general_position
  let ⟨n, m, a, k, p, _, h⟩ := d.sub_identity_direct_sum_submodules
  ⟨n, m, a, k, p, fun M U => (hd M U).trans (h M _)⟩
theorem GenDirectSumSubmodulesMatrixSubCases.sub_eq_submodule_system {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      ValuationSubringFintyCondition (Matrix.fromRows k p) ∧ ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
        e.eval U = (SubmoduleSystem.Sub.pi (fun j => U (a j)) ⊓ SubmoduleSystem.Sub.comap k ⊥).map p :=
  let ⟨d, g_eq_inl, hd⟩ := e.sub_eq_eval_general_position
  let ⟨n, m, a, k, p, surj, h⟩ := d.sub_identity_direct_sum_submodules
  ⟨n, m, a, k, p, surjective_iff_general_position.2 (surj g_eq_inl), fun M U => (hd M U).trans (h M U)⟩

theorem SubmoduleEval.exists_matrix_sub {ι : Type} [Fintype ι] (w : SubmoduleEval R A ι) :
    ∃ (n m : ℕ) (a : Fin n → Option A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ∀ (M : FiniteMassSubmoduleSystem.{u} R) (U : A → M.Sub Unit), FiniteMassSubmoduleSystem.rank (M := M) (w.eval U) =
        FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v fun j => (a j).elim ⊤ U) -
          FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.isUnitGtElim v' fun j => (a j).elim ⊤ U) := by
  obtain ⟨n, m, a, k, p, h⟩ := w.sub_eq_submodule_system
  refine ⟨n, m, a, .of fun r j => Matrix.fromRows k p r ((), j), .of fun r j => k r ((), j), fun M U => ?_⟩
  rw [h, FromRowsMulFromColsEvalTheory.sub_eq_matrix, SubmoduleSystem.Sub.sub_identity_general_position, SubmoduleSystem.Sub.sub_identity_general_position]
theorem SubmoduleEval.tendsto_gt_general_position {I : Type*} (l : Filter I) (M : I → FiniteMassSubmoduleSystem.{u} R) (U : ∀ i, A → (M i).Sub Unit)
    (N : FiniteMassSubmoduleSystem.{u} R) (V : A → N.Sub Unit)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → Option A),
      Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (SubmoduleSystem.Sub.isUnitGtElim v fun j => (a j).elim ⊤ (U i))) l
        (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (SubmoduleSystem.Sub.isUnitGtElim v fun j => (a j).elim ⊤ V))))
    {ι : Type} [Fintype ι] (w : SubmoduleEval R A ι) :
    Tendsto (fun i => FiniteMassSubmoduleSystem.rank (M := M i) (w.eval (U i))) l (𝓝 (FiniteMassSubmoduleSystem.rank (M := N) (w.eval V))) := by
  obtain ⟨n, m, a, v, v', e⟩ := SubmoduleEval.exists_matrix_sub.{u} w
  simp only [e]
  exact (h v a).sub (h v' a)
theorem SubmoduleEval.exists_sub_general_position {ι : Type} [Fintype ι] (w : SubmoduleEval R A ι) : ∃ (l : List A), ∀ (M : FiniteMassSubmoduleSystem.{u} R)
    (U V : A → M.Sub Unit), RealValuedLattice.rankDistance (L := M.Sub ι) (w.eval U) (w.eval V) ≤
      (l.map fun a => RealValuedLattice.rankDistance (U a) (V a)).sum := by
  induction w with
  | gen a => exact ⟨[a], fun M U V => by simp [SubmoduleEval.eval]⟩
  | bot ι => exact ⟨[], fun M U V => (RealValuedLattice.value_eq_zero_directed_partial_sups _).le⟩
  | inf w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (RealValuedLattice.rel_triangle _ (w.eval V ⊓ w'.eval U) _).trans (add_le_add ((RealValuedLattice.rel_identity_add_le_add_le ..).trans (h ..)) ?_)
    rw [SubmoduleEval.eval, inf_comm, inf_comm (w.eval V)]
    exact (RealValuedLattice.rel_identity_add_le_add_le ..).trans (h' ..)
  | sup w w' a b =>
    obtain ⟨l, h⟩ := a
    obtain ⟨l', h'⟩ := b
    refine ⟨l ++ l', fun M U V => ?_⟩
    rw [List.map_append, List.sum_append]
    refine (RealValuedLattice.rel_triangle _ (w.eval V ⊔ w'.eval U) _).trans (add_le_add ((RealValuedLattice.rel_identity_add_le_add_le_directed_partial_sups ..).trans (h ..)) ?_)
    rw [SubmoduleEval.eval, sup_comm, sup_comm (w.eval V)]
    exact (RealValuedLattice.rel_identity_add_le_add_le_directed_partial_sups ..).trans (h' ..)
  | map t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FiniteMassSubmoduleSystem.rank_distance_image_le ..).trans (h ..)⟩
  | comap t _ a =>
    obtain ⟨l, h⟩ := a
    exact ⟨l, fun M U V => (FiniteMassSubmoduleSystem.comap_submodule_bound ..).trans (h ..)⟩
theorem sub_eq_submodule_system_general_position {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) :
    ∃ v' : Matrix ρ κ ℤ, ∀ (M : SubmoduleSystem.{u} ℚ) (U : κ → M.Sub Unit), SubmoduleSystem.Sub.isUnitGtElim v U = SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast ℚ v') U := by
  refine ⟨v.num, fun M U => ?_⟩
  have unit : IsUnit (v.den : ℚ)⁻¹ := (inv_ne_zero (Nat.cast_ne_zero.2 v.den_ne_zero)).isUnit
  rw [SubmoduleSystem.Sub.sub_identity_lattice_systems_and_degrees, SubmoduleSystem.Sub.sub_identity_lattice_systems_and_degrees, ← SubmoduleSystem.Sub.smul_mem_map_smul_eq unit (fun j p => intMatrixCast ℚ v.num j _)]
  congr 1
  funext j p
  exact (congrFun₂ v.inv_denom_smul_num j p.2).symm

namespace LatticeSystem
variable (N : LatticeSystem.{u} R)
private theorem matrix_iff_map_mem_mem {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι R} (h : ValuationSubringFintyCondition t)
    {S : N.toSubmoduleSystem.Sub ι} (hS : S ∈ N.L ι) : S.map t ∈ N.L κ := by
  classical
  obtain ⟨s, hs⟩ := matrix_iff_general_position.1 h
  exact (N.map_mem' t s hs).1 S hS
theorem eval_bound_in_proof_eval_eval_bound {U : A → N.toSubmoduleSystem.Sub Unit} (hU : ∀ a, U a ∈ N.L Unit) {ι : Type} [Fintype ι]
    (e : GenDirectSumSubmodulesMatrixSubCases R A ι) : e.eval U ∈ N.L ι := by
  induction e with
  | gen a => exact hU a
  | specialize_direct_sum _ _ a b => exact N.directSum_mem _ a _ b
  | map t ht _ a => exact N.matrix_iff_map_mem_mem ht a
  | elimFromRows t _ _ a b => exact N.inf_comap_mem t _ a _ b
theorem submodule_system_membership {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ R} (hvImpl : ValuationSubringFintyCondition v)
    {U : κ → N.toSubmoduleSystem.Sub Unit} (hU : ∀ i, U i ∈ N.L Unit) : SubmoduleSystem.Sub.isUnitGtElim v U ∈ N.L ρ := by
  obtain ⟨s, hs⟩ := hvImpl
  rw [SubmoduleSystem.Sub.sub_identity_lattice_systems_and_degrees]
  refine N.matrix_iff_map_mem_mem (t := .of fun r p => v r p.2) ⟨.of fun p r => s p.2 r, fun r r' => ?_⟩ (comap_membership hU)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hs r r'
def GeneralPositionImpl (U : A → N.toSubmoduleSystem.Sub Unit) : Prop :=
  (∀ a, U a ∈ N.L Unit) ∧ ∀ (ι : Type) [Fintype ι], ∀ S ∈ N.L ι, ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ e : GenDirectSumSubmodulesMatrixSubCases R A ι, N.rel S (e.eval U) + N.rel (e.eval U) S < ε
end LatticeSystem

theorem GenDirectSumSubmodulesMatrixSubCases.sub_eq_integral_identity {ι : Type} [Fintype ι] (e : GenDirectSumSubmodulesMatrixSubCases R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (v : Matrix (Fin m ⊕ ι) (Fin n) R) (v' : Matrix (Fin m) (Fin n) R),
      ValuationSubringFintyCondition v ∧ ValuationSubringFintyCondition v' ∧ ∀ (N : LatticeSystem.{u} R) (U : A → N.toSubmoduleSystem.Sub Unit), (∀ a, U a ∈ N.L Unit) →
        N.logIndex (e.eval U) = N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun j => U (a j)) - N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v' fun j => U (a j)) := by
  obtain ⟨n, m, a, k, p, g_eq_inl, h⟩ := e.sub_eq_submodule_system
  refine ⟨n, m, a, _, _, g_eq_inl.det_ne_zero_trunc_comap_eq, g_eq_inl.log_height_le_finrank_general_position.det_ne_zero_trunc_comap_eq, fun N U hU => ?_⟩
  rw [h, FromRowsMulFromColsEvalTheory.integral_identity_identity_direct_sum_submodules N _ k p (N.matrix_iff_map_mem_mem g_eq_inl (LatticeSystem.comap_membership fun j => hU (a j))),
    SubmoduleSystem.Sub.sub_identity_general_position, SubmoduleSystem.Sub.sub_identity_general_position]
theorem GenDirectSumSubmodulesMatrixSubCases.integral_identity_identity_sub_eq_app (N N' : LatticeSystem.{u} R) (U : A → N.toSubmoduleSystem.Sub Unit) (U' : A → N'.toSubmoduleSystem.Sub Unit)
    (hU : ∀ a, U a ∈ N.L Unit) (hU' : ∀ a, U' a ∈ N'.L Unit) (c : ℝ≥0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ R) (a : κ → A), ValuationSubringFintyCondition v →
      N'.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun j => U' (a j)) = c * N.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun j => U (a j)))
    {ι : Type} [Fintype ι] (e e' : GenDirectSumSubmodulesMatrixSubCases R A ι) : N'.logIndex (e.eval U') = c * N.logIndex (e.eval U) ∧
      N'.rel (e.eval U') (e'.eval U') = c * N.rel (e.eval U) (e'.eval U) := by
  classical
  have integralIdentity : ∀ e : GenDirectSumSubmodulesMatrixSubCases R A ι, N'.logIndex (e.eval U') = c * N.logIndex (e.eval U) := fun e => by
    obtain ⟨n, m, a, v, v', hvImpl, hv', value⟩ := e.sub_eq_integral_identity
    rw [value N U hU, value N' U' hU', h v a hvImpl, h v' a hv', mul_sub]
  have rel : ∀ (P : LatticeSystem.{u} R) (V : A → P.toSubmoduleSystem.Sub Unit), (∀ a, V a ∈ P.L Unit) → P.rel (e.eval V) (e'.eval V) =
      ENNReal.ofReal (P.logIndex (e.eval V) - P.logIndex ((e.elimFromRows 1 e').eval V)) := fun P V hV => by
    rw [GenDirectSumSubmodulesMatrixSubCases.eval, SubmoduleSystem.Sub.comap_one]
    exact LatticeSystem.rel_eq_enn_real_lattice_system ⟨_, P.eval_bound_in_proof_eval_eval_bound hV e⟩ ⟨_, P.eval_bound_in_proof_eval_eval_bound hV e'⟩
  refine ⟨integralIdentity e, ?_⟩
  rw [rel N U hU, rel N' U' hU', integralIdentity, integralIdentity, ← mul_sub, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end ArithmeticProofFramework
