-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.MeasuredSubmoduleSystem

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R}

structure ValuationSubringMvPolynomial (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  matrixSubLenEq : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ SubmoduleSystem.Sub.comap t ⊥) + l (A.map t)

namespace ValuationSubringMvPolynomial
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : ValuationSubringMvPolynomial l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem number_field_eq_one : l (⊥ : M.Sub ι) = 0 := by
  have := h.matrixSubLenEq (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, SubmoduleSystem.Sub.sub_eq_bot_submodule_system] at this
  linarith

theorem submodule_system_sub_eq_direct_sum_submodules (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, arithmeticAction M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.matrixSubLenEq t A, this, h.number_field_eq_one, zero_add]

theorem sel_inl_eq (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.submodule_system_sub_eq_direct_sum_submodules (selImpl R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (SubmoduleSystem.Sub.ext fun y => SubmoduleSystem.Sub.sel_iff.trans (hA y).symm)
  · rw [arithmetic_action_identity_set_like] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem specialize_direct_sum (A : M.Sub ι) (B : M.Sub κ) : l (A.directSum B) = l A + l B := by
  have hkerImpl : ∀ x : ι ⊕ κ → M.W, x ∈ (SubmoduleSystem.Sub.comap (selImpl R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => SubmoduleSystem.Sub.comap_submodule_iff_order_on_submodules
  rw [h.matrixSubLenEq (selImpl R Sum.inr) (A.directSum B)]
  congr 1
  · refine h.sel_inl_eq _ A (fun x hx _ => (hkerImpl x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (hkerImpl _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (SubmoduleSystem.Sub.ext fun y => SubmoduleSystem.Sub.sel_iff.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem sub_direct_sum_submodules (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.comap t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, arithmeticAction M.W (Matrix.fromCols t 1) x = arithmeticAction M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [arithmetic_action_from_cols, arithmetic_action_eq_eval]; rfl
  rw [← h.specialize_direct_sum A B, h.matrixSubLenEq (Matrix.fromCols t 1) (A.directSum B), add_comm]
  congr 1
  · refine (h.sel_inl_eq _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : arithmeticAction M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-arithmeticAction M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : arithmeticAction M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, SubmoduleSystem.Sub.submodule_system_iff_arithmetic_action.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (SubmoduleSystem.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hvImpl, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, hvImpl⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem tow_gt : SubmoduleSystemRelSubRelMapDataMeasuredSubmoduleSystem M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_eq_zero e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  hRelIdentity A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.sub_direct_sum_submodules t A B]

end ValuationSubringMvPolynomial
end ArithmeticProofFramework.PreorderOrderTopTheory
