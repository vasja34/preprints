-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.OrderOnSubmodules

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
open SubmoduleSystem
universe u
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] {𝒰 : Set (M.Sub Unit)}

def SubMatrixLowRelEqCases (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R) (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ arithmeticAction M.W k x = 0 ∧ arithmeticAction M.W p x = y

private theorem elim_iff_direct_sum_submodules {α β : Type} {f : α → M.W} {g : β → M.W} : Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]

theorem SubMatrixLowRelEqCases.gen {U} (hU : U ∈ 𝒰) : SubMatrixLowRelEqCases 𝒰 U := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => ?_⟩
  simp only [arithmetic_action_eq_zero, arithmetic_action_eq_eval]
  exact ⟨fun hy => ⟨y, fun _ => hy, trivial, rfl⟩, fun ⟨x, hx, _, e⟩ => e ▸ hx ()⟩

theorem SubMatrixLowRelEqCases.number_field_eq_one : SubMatrixLowRelEqCases 𝒰 (⊥ : M.Sub ι) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => ⊤, 0, 0, fun _ => .inr rfl, fun y => ?_⟩
  simp only [arithmetic_action_eq_zero]
  exact ⟨fun hy => ⟨0, fun _ => trivial, trivial, hy.symm⟩, fun ⟨_, _, _, e⟩ => e.symm⟩

theorem SubMatrixLowRelEqCases.map (t : Matrix κ ι R) {A : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) : SubMatrixLowRelEqCases 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  refine ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => ?_⟩
  simp only [Sub.spec_iff_top, hA, arithmetic_action_identity]
  exact ⟨fun ⟨_, ⟨x, hx, hk, e⟩, e'⟩ => ⟨x, hx, hk, e ▸ e'⟩, fun ⟨x, hx, hk, e⟩ => ⟨_, ⟨x, hx, hk, rfl⟩, e⟩⟩

theorem SubMatrixLowRelEqCases.comap_submodule (t : Matrix κ ι R) {B : M.Sub κ} (h : SubMatrixLowRelEqCases 𝒰 B) : SubMatrixLowRelEqCases 𝒰 (B.comap t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨ι ⊕ n, m ⊕ κ, inferInstance, inferInstance, Sum.elim (fun _ => ⊤) U, Matrix.fromBlocks 0 k (-t) p,
    selImpl R Sum.inl, Sum.forall.2 ⟨fun _ => .inr rfl, hU⟩, fun y => ?_⟩
  simp only [Sub.submodule_system_iff_arithmetic_action, hB, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_eq_zero, zero_add, arithmetic_action_neg, arithmetic_action_identity_set_like, elim_iff_direct_sum_submodules,
    neg_add_eq_zero]
  exact ⟨fun ⟨x, hx, hk, e⟩ => ⟨Sum.elim y x, Sum.forall.2 ⟨fun _ => trivial, hx⟩, ⟨hk, e.symm⟩, rfl⟩,
    fun ⟨x, hx, ⟨hk, e⟩, e'⟩ => ⟨_, fun j => hx (.inr j), hk, e' ▸ e.symm⟩⟩

theorem SubMatrixLowRelEqCases.submodule_eq_top {A B : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) (h' : SubMatrixLowRelEqCases 𝒰 B) : SubMatrixLowRelEqCases 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U', Matrix.fromBlocks k 0 0 k',
    Matrix.fromCols p p', Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.coe_sup_subspace, Submodule.mem_sup, hA, hB, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_from_cols, arithmetic_action_eq_zero, zero_add, add_zero,
    elim_iff_direct_sum_submodules]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩

theorem SubMatrixLowRelEqCases.degree_of_le_n {A B : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) (h' : SubMatrixLowRelEqCases 𝒰 B) : SubMatrixLowRelEqCases 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromBlocks k 0 0 k') (Matrix.fromCols (-p) p'), Matrix.fromCols p 0,
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.sub_matrix_eq, Submodule.mem_inf, hA, hB, arithmetic_action_eq_elim, arithmetic_action_eq_elim_matrix_action_and_direct_sum, arithmetic_action_from_cols, arithmetic_action_eq_zero, arithmetic_action_neg,
    zero_add, add_zero, elim_iff_direct_sum_submodules, neg_add_eq_zero]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩

theorem gen_bot_comap_submodule {A : M.Sub ι} (h : GeneratedBy 𝒰 ι A) : SubMatrixLowRelEqCases 𝒰 A := by
  induction h with
  | gen hU => exact .gen hU
  | bot => exact .number_field_eq_one
  | inf _ _ a b => exact a.degree_of_le_n b
  | sup _ _ a b => exact a.submodule_eq_top b
  | map t _ a => exact a.map t
  | comap t _ a => exact a.comap_submodule t

theorem SubMatrixLowRelEqCases.fin {A : M.Sub ι} (h : SubMatrixLowRelEqCases 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R) (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.pi U ⊓ Sub.comap k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let a := (Fintype.equivFin n).symm
  let b := (Fintype.equivFin m).symm
  let e : Unit × Fin (Fintype.card n) ≃ n := (Equiv.uniqueProd _ _).trans a
  refine ⟨_, _, U ∘ a, k.submatrix b e, p.submatrix id e, fun j => hU _, Sub.ext fun y => ?_⟩
  have kernel : ∀ z : m → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
    ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
  simp only [hA, Sub.spec_iff_top, Sub.sub_matrix_eq, Submodule.mem_inf, Sub.submodule_system_iff, Sub.submodule_system_iff_arithmetic_action, arithmetic_action_identity_function, Sub.coe_bot,
    Submodule.mem_bot, kernel, Function.comp_id]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    have back : (x ∘ e) ∘ e.symm = x := funext fun j => congrArg x (e.apply_symm_apply j)
    exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
  · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
    refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)

end ArithmeticProofFramework.CompLeftFromRowsTheory
