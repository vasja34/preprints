-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open Matrix
noncomputable section
namespace ArithmeticProofFramework.FromRowsMulFromColsEvalTheory
open SubmoduleSystem SubmoduleSystem.Sub
universe u

structure MatrixAttributeFromColsData (R A ι : Type) : Type 1 where
  {ν μ : Type}
  [fromColsMeasuredSystems : Fintype ν]
  [fromColsFromColsFromRows : Fintype μ]
  a : ν → A
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] MatrixAttributeFromColsData.fromColsMeasuredSystems MatrixAttributeFromColsData.fromColsFromColsFromRows

namespace MatrixAttributeFromColsData
variable {R : Type} [CommRing R] {A ι κ : Type} [Fintype ι] [Fintype κ] {M : SubmoduleSystem.{u} R}

def eval (d : MatrixAttributeFromColsData R A ι) (U : A → M.Sub Unit) : M.Sub ι :=
  ((Sub.pi fun j => U (d.a j)).comap (selImpl R Prod.snd) ⊓ comap d.k ⊥).map d.p

def ValuationSubringFintyCondition (d : MatrixAttributeFromColsData R A ι) : Prop := ∀ y z, ∃ x, arithmeticAction R d.k x = y ∧ arithmeticAction R d.p x = z

def gen (a : A) : MatrixAttributeFromColsData R A Unit := ⟨fun _ : Unit => a, (0 : Matrix Empty Unit R), 1⟩
def numberFieldEqOne (ι : Type) : MatrixAttributeFromColsData R A ι := ⟨(Empty.elim : Empty → A), (0 : Matrix Empty Empty R), 0⟩
open Classical in
def pow (a : A) (ι : Type) [Fintype ι] : MatrixAttributeFromColsData R A ι := ⟨fun _ : ι => a, (0 : Matrix Empty ι R), 1⟩
def map (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) : MatrixAttributeFromColsData R A κ := ⟨d.a, d.k, t * d.p⟩
def submoduleEqTop (d d' : MatrixAttributeFromColsData R A ι) : MatrixAttributeFromColsData R A ι := ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromCols d.p d'.p⟩
def specialize_direct_sum (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) : MatrixAttributeFromColsData R A (ι ⊕ κ) :=
  ⟨Sum.elim d.a d'.a, fromBlocks d.k 0 0 d'.k, fromBlocks d.p 0 0 d'.p⟩
def elimFromRows (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) : MatrixAttributeFromColsData R A ι :=
  ⟨Sum.elim d.a d'.a, fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p)), fromCols d.p 0⟩

section Eval
variable (U : A → M.Sub Unit)

theorem eval_iff_arithmetic_action {d : MatrixAttributeFromColsData R A ι} {y} : y ∈ (d.eval U).1 ↔
    ∃ x, (∀ j, (fun _ => x j) ∈ (U (d.a j)).1) ∧ arithmeticAction M.W d.k x = 0 ∧ arithmeticAction M.W d.p x = y := by
  simp only [eval, spec_iff_top, iff_iff, submodule_system_iff, submodule_system_iff_arithmetic_action, arithmetic_action_identity_set_like, sub_iff_s_identity, and_assoc]
  rfl

private theorem elim_iff_direct_sum_submodules {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem gen_identity_from_rows_from_cols (a : A) : (gen a).eval U = U a := Sub.ext fun y => by
  simp only [eval_iff_arithmetic_action, gen, arithmetic_action_eq_zero, arithmetic_action_eq_eval]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx (), fun hy => ⟨y, fun _ => hy, trivial, rfl⟩⟩

theorem eval_eq_bot : (numberFieldEqOne ι).eval U = ⊥ := matrix_eq_bot _

theorem eval_identity_direct_sum_submodules (a : A) : (pow a ι).eval U = (U a).pow ι := Sub.ext fun y => by
  simp only [eval_iff_arithmetic_action, pow, arithmetic_action_eq_zero, arithmetic_action_eq_eval, aeval_mem_submodule_fix_sub]
  exact ⟨fun ⟨x, hx, _, e⟩ => e ▸ hx, fun hy => ⟨y, hy, trivial, rfl⟩⟩

theorem eval_identity_from_rows_from_cols (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) : (d.map t).eval U = (d.eval U).map t :=
  (Sub.h_identity ..).symm

theorem eval_identity_matrix_attribute_from_cols_data (d d' : MatrixAttributeFromColsData R A ι) : (d.submoduleEqTop d').eval U = d.eval U ⊔ d'.eval U := Sub.ext fun y => by
  simp only [add_iff_s_identity, eval_iff_arithmetic_action, submoduleEqTop, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_from_cols, arithmetic_action_eq_zero, zero_add, add_zero, elim_iff_direct_sum_submodules]
  constructor
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩

theorem direct_sum_submodules_eq_eval (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) : (d.specialize_direct_sum d').eval U = (d.eval U).directSum (d'.eval U) :=
  Sub.ext fun y => by
    simp only [direct_sum_submodules_iff_inl, eval_iff_arithmetic_action, specialize_direct_sum, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, zero_add, add_zero, elim_iff_direct_sum_submodules]
    constructor
    · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
      exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', rfl⟩
    · rintro ⟨⟨x, hx, hk, e⟩, x', hx', hk', e'⟩
      exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun e'⟩)⟩

theorem eval_identity_lattice_systems_and_degrees (t : Matrix κ ι R) (d : MatrixAttributeFromColsData R A ι) (d' : MatrixAttributeFromColsData R A κ) :
    (d.elimFromRows t d').eval U = d.eval U ⊓ (d'.eval U).comap t := Sub.ext fun y => by
  simp only [iff_iff, submodule_system_iff_arithmetic_action, eval_iff_arithmetic_action, elimFromRows, arithmetic_action_eq_elim, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_from_cols, arithmetic_action_eq_zero, arithmetic_action_neg,
    arithmetic_action_identity, zero_add, add_zero, elim_iff_direct_sum_submodules, add_neg_eq_zero]
  constructor
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
end Eval

section PlaneOcticParametrization
theorem gen_in_proof_direct_sum_submodules (a : A) : (gen a : MatrixAttributeFromColsData R A Unit).ValuationSubringFintyCondition := fun _ z => ⟨z, funext Empty.rec, arithmetic_action_eq_eval z⟩

omit [Fintype κ] in
theorem ValuationSubringFintyCondition.map {t : Matrix κ ι R} (ht : Function.Surjective (arithmeticAction R t)) {d : MatrixAttributeFromColsData R A ι} (h : d.ValuationSubringFintyCondition) :
    (d.map t).ValuationSubringFintyCondition := fun y z => by
  obtain ⟨z, rfl⟩ := ht z
  obtain ⟨x, hk, rfl⟩ := h y z
  exact ⟨x, hk, arithmetic_action_identity ..⟩

omit [Fintype ι] [Fintype κ] in
theorem ValuationSubringFintyCondition.specialize_direct_sum {d : MatrixAttributeFromColsData R A ι} {d' : MatrixAttributeFromColsData R A κ} (h : d.ValuationSubringFintyCondition) (h' : d'.ValuationSubringFintyCondition) : (d.specialize_direct_sum d').ValuationSubringFintyCondition := by
  change ∀ y z, ∃ x, arithmeticAction R (fromBlocks d.k 0 0 d'.k) x = y ∧ arithmeticAction R (fromBlocks d.p 0 0 d'.p) x = z
  simp only [arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h (y ∘ .inl) (z ∘ .inl)
  obtain ⟨x', hk', hp'⟩ := h' (y ∘ .inr) (z ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', Sum.elim_comp_inl_inr, and_self]

theorem ValuationSubringFintyCondition.elim_from_rows (t : Matrix κ ι R) {d : MatrixAttributeFromColsData R A ι} {d' : MatrixAttributeFromColsData R A κ} (h : d.ValuationSubringFintyCondition) (h' : d'.ValuationSubringFintyCondition) :
    (d.elimFromRows t d').ValuationSubringFintyCondition := by
  change ∀ y z, ∃ x, arithmeticAction R (fromRows (fromBlocks d.k 0 0 d'.k) (fromCols (t * d.p) (-d'.p))) x = y ∧
    arithmeticAction R (fromCols d.p (0 : Matrix ι d'.ν R)) x = z
  simp only [arithmetic_action_eq_elim, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_from_cols, arithmetic_action_eq_zero, arithmetic_action_neg, arithmetic_action_identity, zero_add, add_zero]
  intro y z
  obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ .inl) z
  obtain ⟨x', hk', hp'⟩ := h' ((y ∘ .inl) ∘ .inr) (arithmeticAction R t z - y ∘ .inr)
  refine ⟨Sum.elim x x', ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, hk, hk', hp, hp', neg_sub, add_sub_cancel, Sum.elim_comp_inl_inr, and_self]
end PlaneOcticParametrization

theorem sub_identity_direct_sum_submodules (d : MatrixAttributeFromColsData R A ι) :
    ∃ (n m : ℕ) (a : Fin n → A) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (d.ValuationSubringFintyCondition → Function.Surjective (arithmeticAction R (fromRows k p))) ∧ ∀ (M : SubmoduleSystem.{u} R) (U : A → M.Sub Unit),
        d.eval U = (Sub.pi (fun j => U (a j)) ⊓ comap k ⊥).map p := by
  let a := (Fintype.equivFin d.ν).symm
  let b := (Fintype.equivFin d.μ).symm
  let e : Unit × Fin (Fintype.card d.ν) ≃ d.ν := (Equiv.uniqueProd _ _).trans a
  have back : ∀ {W : Type _} (x : d.ν → W), (x ∘ e) ∘ e.symm = x := fun x =>
    funext fun j => congrArg x (e.apply_symm_apply j)
  refine ⟨_, _, d.a ∘ a, d.k.submatrix b e, d.p.submatrix id e, fun h y => ?_, fun M U => Sub.ext fun y => ?_⟩
  · obtain ⟨x, hk, hp⟩ := h ((y ∘ .inl) ∘ b.symm) (y ∘ .inr)
    refine ⟨x ∘ e, ?_⟩
    simp only [arithmetic_action_eq_elim, arithmetic_action_identity_function, Function.comp_assoc, e.self_comp_symm, b.symm_comp_self, hk, hp,
      Function.comp_id, Sum.elim_comp_inl_inr]
  · have kernel : ∀ z : d.μ → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
      ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
    simp only [eval_iff_arithmetic_action, spec_iff_top, iff_iff, submodule_system_iff, submodule_system_iff_arithmetic_action, arithmetic_action_identity_function, sub_iff_s_identity, kernel, Function.comp_id]
    constructor
    · rintro ⟨x, hx, hk, rfl⟩
      exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
      exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end MatrixAttributeFromColsData

theorem integral_identity_identity_direct_sum_submodules {R : Type} [CommRing R] (N : LatticeSystem.{u} R) {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : N.toSubmoduleSystem.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) (h : S.map (fromRows k p) ∈ N.L (κ ⊕ ι)) :
    N.logIndex ((S ⊓ comap k ⊥).map p) = N.logIndex (S.map (fromRows k p)) - N.logIndex (S.map k) := by
  classical
  have split := LatticeSystem.integral_identity_eq_deg (μ := ι) (κ := κ) (fromRows 0 1) (fromCols 1 0) (fromCols 0 1) (fromRows 1 0)
    (by simp [fromCols_mul_fromRows]) (by simp [fromCols_mul_fromRows])
    (by rw [fromRows_mul_fromCols, fromRows_mul_fromCols]; simp [fromBlocks_add])
    (by simp [fromCols_mul_fromRows]) h
  have sub : (S.map (fromRows k p)).comap (fromRows 0 1) = (S ⊓ comap k ⊥).map p := Sub.ext fun y => by
    simp only [submodule_system_iff_arithmetic_action, spec_iff_top, iff_iff, sub_iff_s_identity, arithmetic_action_eq_elim, arithmetic_action_eq_zero, arithmetic_action_eq_eval, Sum.elim_eq_iff, and_assoc]
  rw [split, sub, Sub.h_identity, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, add_sub_cancel_right]

theorem sub_eq_matrix {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
    [Fintype μ] (S : M.Sub μ) (k : Matrix κ μ R) (p : Matrix ι μ R) :
    FiniteMassSubmoduleSystem.rank ((S ⊓ comap k ⊥).map p : M.Sub ι) =
      FiniteMassSubmoduleSystem.rank (S.map (fromRows k p) : M.Sub _) - FiniteMassSubmoduleSystem.rank (S.map k : M.Sub κ) := by
  have kernel : comap (fromRows k p) (⊥ : M.Sub _) = comap k ⊥ ⊓ comap p ⊥ := Sub.ext fun x => by
    simp [arithmetic_action_eq_elim, funext_iff]
  have h₁ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker k S
  have h₂ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (fromRows k p) S
  have h₃ := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker p (S ⊓ comap k ⊥)
  rw [kernel, ← inf_assoc] at h₂
  linarith

end ArithmeticProofFramework.FromRowsMulFromColsEvalTheory
