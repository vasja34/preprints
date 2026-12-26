-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.Transfer

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)

noncomputable section
variable [Val]

abbrev DEqAdd (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev IntermediateFieldFinInf (x : ℕ) := Bool × Fin (x + 2)
abbrev IntermediateFieldMatrix (x : ℕ) := DEqAdd x ⊕ IntermediateFieldFinInf x
abbrev MatrixMatchingTransfer (x w : ℕ) := IntermediateFieldMatrix x ⊕ DEqAdd x × Fin w
abbrev MatrixAddSubgroup (x w : ℕ) := Bool → (MatrixMatchingTransfer x w ⊕ (AddSubgroupInProof x w ⊕ SubmoduleElimComp x w) ⊕ Bool × AddSubgroupInProof x w → F) → SubmoduleAddMonoidAlgebraFrame
abbrev SubmoduleExistsNumberFieldMvPolynomial (J T : Type) (x w : ℕ) := (J × InlTransfer (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev AddSubgroupSubmodule (J submoduleSubmonoidEnd T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × AddSubgroupInProof c w) ⊕ SubmoduleExistsNumberFieldMvPolynomial J T x w → F) → SubmoduleAddMonoidAlgebraFrame

variable {x w : ℕ} {J submoduleSubmonoidEnd T L : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype L]
  (A : MatrixAddSubgroup x w) (IsOpenIsConnectedCondition : AddSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : IntermediateFieldMatrix x ↪ Fin w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)

def submoduleActInrCondition (t : Bool × L → F) : SubmoduleAddMonoidAlgebraFrame := adjoinEqTop (∀ k, t (false, k) = t (true, k))
def matrixActInrCondition (b : J → F) (p : J × (Bool ⊕ submoduleSubmonoidEnd)) : F := p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def finiteDimensionalNeIsIntegral (u : J → MatrixMatchingTransfer x w → F) (o : Option (DEqAdd x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r))) (c p.1 (.inl false)))
    (Function.extend etaleLam (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def existsMatrixTrace (c : Bool ⊕ submoduleSubmonoidEnd → F) (u : MatrixMatchingTransfer x w → F) (σ : SubmoduleElimComp x w → F) (y : AddSubgroupInProof x w → F) (t : Bool × AddSubgroupInProof x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * submoduleActInrCondition t
  else adjoinEqTop (u = 0 ∧ σ = 0) * submoduleActInrCondition t
def algebraicIndependentEqZero (m : J → IntermediateFieldMatrix x → F) (σ : J → SubmoduleElimComp x w → F) (κ : IntermediateFieldFinInf x) (y : SubmoduleExistsNumberFieldMvPolynomial J T x w → F) : SubmoduleAddMonoidAlgebraFrame :=
  IsOpenIsConnectedCondition κ.2 (Sum.elim (Sum.elim (matrixActInrCondition c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def fderivIdentityInl : J → J := (fderiv_identity c).choose
def InlCondition (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def ElimCondition : Prop := ∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hvImpl a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hvImpl a
def ElimActCondition : Prop := ∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def ActInrCondition (act : F) (m : IntermediateFieldMatrix x → F) : Prop := (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  hvImpl (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * hvImpl fun r => m (.inl r)

lemma cast_eq_one {a : F} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma fderiv_identity_act_inr_condition (h : RangeRenaming c) : IsAlgebraicInlIdentityCondition c (fderivIdentityInl c) := (fderiv_identity c).choose_spec h

variable {A c} {π : J → J}
lemma inl_condition_iff (h : IsAlgebraicInlIdentityCondition c π) (j) : π (π j) = j ∧ (π j = j → InlCondition c j) ∧ (π j ≠ j → (InlCondition c (π j) ↔ ¬ InlCondition c j)) := by
  have := h j; have := h (π j); have := @cast_eq_one _ (c j (.inl false)); have := @cast_eq_one _ (c (π j) (.inl false))
  grind [InlCondition]
lemma inl_identity_act_inr_condition (h : IsAlgebraicInlIdentityCondition c π) {j} (n : π j ≠ j) (a : InlCondition c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have := h j; have := h (π j); grind [InlCondition]
lemma inl_ne_one (h : IsAlgebraicInlIdentityCondition c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := fun o => ((h j).2.2 o).1 (by rw [n])
lemma inl_eq_one_act_inr_condition (h : IsAlgebraicInlIdentityCondition c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 :=
  ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma iff_range_renaming_matrix_act_inr_condition (h : IsAlgebraicInlIdentityCondition c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    RangeRenaming (fun j k => matrixActInrCondition c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, InlInrCondition (fun j k => matrixActInrCondition c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k :=
  h.intermediate_field_gt _ (fun i m => ⟨not_not.1 fun o => cast_eq_one.2 ((a i).1 o) m, (a i).2.symm.trans m⟩) (fun _ => rfl)
    fun _ _ => .rfl
lemma iff_inl (h : IsAlgebraicInlIdentityCondition c π) (y : J → L → F) :
    (∀ i j, InlInrCondition c i j → ∀ k, y i k = y j k) ↔ ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k :=
  (h.intermediate_field_gt c (fun _ a => ⟨a, inl_eq_one_act_inr_condition h a⟩) (fun _ => rfl) fun _ _ => .rfl).2 y

lemma value_eq_zero_range (h1 : ElimCondition A) {c : Bool ⊕ submoduleSubmonoidEnd → F} {u σ y t} (h : existsMatrixTrace A c u σ y t ≠ 0) :
    ActInrCondition (c (.inl true)) (fun k => u (.inl k)) ∧ (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  have k := fun b => h1 b ((u ∘ .inl) ∘ .inl) ((u ∘ .inl) ∘ .inr) (u ∘ .inr) y σ t
  simp only [Sum.elim_comp_inl_inr] at k
  unfold existsMatrixTrace at h
  split_ifs at h with a
  · exact ⟨⟨(absurd a ·), (k _ h).2.2⟩, (k _ h).1, (k _ h).2.1⟩
  · have k := k _ (left_ne_zero_of_mul h)
    exact ⟨⟨(absurd a ·), k.2.2⟩, k.1, k.2.1⟩
  · obtain ⟨rfl, rfl⟩ := prod_identity_indep (left_ne_zero_of_mul h)
    simp [ActInrCondition, wt, hvImpl, funext_iff]

lemma etale_lam_eq_range_renaming_act_inr_condition {u : J → MatrixMatchingTransfer x w → F} (z : ∀ j, ActInrCondition (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, prImpl (finiteDimensionalNeIsIntegral etaleLam em c u o) = adjoinEqTop (RangeRenaming c ∧ ∀ j, u j = u (fderivIdentityInl c j)) := by
  simp only [prImpl, prod_identity, Option.forall]
  refine propext_exacts_eq (and_assoc.trans (and_congr (by simp only [RangeRenaming, InlInrCondition, finiteDimensionalNeIsIntegral, Sum.elim_inl, Sum.elim_inr, extend_iff]; rfl)
    .rfl) |>.trans (and_congr_right fun v => ?_))
  have h := fderiv_identity_act_inr_condition c v
  generalize fderivIdentityInl c = π at h
  have k := fun o a => h.intermediate_field_gt (V := Fin w) (fun j k => finiteDimensionalNeIsIntegral etaleLam em c u o (j, .inl k)) a
    (fun _ => rfl) fun i j => extend_iff etaleLam (fun k => c i (.inr k)) fun k => c j (.inr k)
  have mvPolynomialInProof : (∀ i j, InlInrCondition (fun j k => finiteDimensionalNeIsIntegral etaleLam em c u none (j, .inl k)) i j →
      ∀ k, finiteDimensionalNeIsIntegral etaleLam em c u none (i, .inr k) = finiteDimensionalNeIsIntegral etaleLam em c u none (j, .inr k)) ↔
      ∀ i k, u i (.inl k) = u (π i) (.inl k) := by
    refine ((k none fun i a => ⟨a, inl_eq_one_act_inr_condition h a⟩).2 _).trans (forall_congr' fun i => ⟨fun e => ?_, fun e _ => ?_⟩)
    · by_cases a : c i (.inl true) = 1
      exacts [(extend_iff em _ _).1 (e a), by rw [(h i).2.1 a]; exact fun _ => rfl]
    · exact (extend_iff em _ _).2 e
  rw [mvPolynomialInProof]
  have k1Impl := fun (e : ∀ i k, u i (.inl k) = u (π i) (.inl k)) r => k (some r) fun i a =>
    ⟨not_not.1 fun o => cast_eq_one.2 (congrFun ((z i).1.1 o) (.inl r)) a, (e i (.inl r)).symm.trans a⟩
  refine ⟨fun ⟨e, H⟩ i => funext ?_, fun H => ?_⟩
  · rintro (q | ⟨r, q⟩)
    · exact e i q
    by_cases a : u i (.inl (.inl r)) = 1
    · exact ((k1Impl e r).2 _).1 (H _).2 i a _
    · exact ((z i).2 _ _ (cast_eq_one.1 a)).trans ((z _).2 _ _ ((e i _).symm.trans (cast_eq_one.1 a))).symm
  · have e : ∀ i k, u i (.inl k) = u (π i) (.inl k) := fun i k => congrFun (H i) _
    exact ⟨e, fun r => ⟨(k1Impl e r).1, ((k1Impl e r).2 _).2 fun i _ _ => congrFun (H i) _⟩⟩

lemma iff_range_renaming_matrix (h : IsAlgebraicInlIdentityCondition c π) {m : J → IntermediateFieldMatrix x → F} (z : ∀ j, ActInrCondition (c j (.inl true)) (m j)) (e : ∀ j, m j = m (π j))
    (κ : IntermediateFieldFinInf x) : RangeRenaming (fun j k => matrixActInrCondition c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, InlInrCondition (fun j k => matrixActInrCondition c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k :=
  iff_range_renaming_matrix_act_inr_condition h fun j => ⟨fun o => congrFun ((z j).1 o) _, congrFun (e j) _⟩

lemma intermediate_field_iff_act_inr_condition (h : IsAlgebraicInlIdentityCondition c π) {m : J → IntermediateFieldMatrix x → F} {σ : J → SubmoduleElimComp x w → F} (z : ∀ j, ActInrCondition (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔ ∀ κ : IntermediateFieldFinInf x, ∀ i j, InlInrCondition (fun j k => matrixActInrCondition c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  have k := fun κ : IntermediateFieldFinInf x => (iff_range_renaming_matrix (L := AddSubgroupInProof κ.2 w) h z e κ).2 fun j k => σ j (κ.1, ⟨κ.2, k⟩)
  refine ⟨fun H κ => (k κ).2 fun i _ _ => congrFun (H i) _, fun H i => funext fun p => ?_⟩
  by_cases a : m i (.inr (p.1, p.2.1)) = 1
  · exact (k _).1 (H _) i a _
  · exact (z' _ _ _ _ (cast_eq_one.1 a)).trans (z' _ _ _ _ ((congrFun (e i) _).symm.trans (cast_eq_one.1 a))).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
