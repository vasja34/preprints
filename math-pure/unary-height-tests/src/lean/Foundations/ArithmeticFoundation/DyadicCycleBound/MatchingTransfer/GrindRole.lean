-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {J ι α : Type}

lemma card_gt_grind_role {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, MvPolynomialInlCarrier A (φ k)) :
    MvPolynomialInlCarrier (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def FinrankIdentity : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => FinrankIdentity r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ FinrankIdentity r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ FinrankIdentity r ((g r)⁻¹ j))
lemma finrank_bound_grind_role {r r' j} (h : r ≤ r') : FinrankIdentity g ty r' j → FinrankIdentity g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma pow_gt_finrank_identity {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, MvPolynomialInlCarrier 2 (ty · j)) (r j) :
    MvPolynomialInlCarrier (2 * 6 ^ r) fun x => (ty x j, FinrankIdentity g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).star_identity (MvPolynomialInlCarrier.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).star_identity ((i (g r j)).star_identity (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def valuationStrictBound (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def FinrankIdentityConditionGrindRole (y : J) (r : Fin (D + 1)) : Prop := ty ((valuationStrictBound g D r)⁻¹ y) false ∧ FinrankIdentity g ty r ((valuationStrictBound g D r)⁻¹ y) ∧ FinrankIdentity g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma not_finrank_identity {y r r'} (h : FinrankIdentityConditionGrindRole g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ FinrankIdentity g ty r' y ∧ ¬ FinrankIdentity g ty r' ((valuationStrictBound g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [FinrankIdentityConditionGrindRole, valuationStrictBound, n, ite_false] at h ⊢
  exact ⟨fun f => (finrank_bound_grind_role _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (finrank_bound_grind_role _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma r_identity_grind_role {y y' r r'} (h : FinrankIdentityConditionGrindRole g ty D y r) (h' : FinrankIdentityConditionGrindRole g ty D y' r')
    (e : y = y' ∨ (valuationStrictBound g D r)⁻¹ y = (valuationStrictBound g D r')⁻¹ y') : r = r' := by
  have := not_finrank_identity h (r' := r') (l' := r'.is_le); have := not_finrank_identity h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma exists_absurd_succ {j r} (l : r ≤ D) (h : ¬ FinrankIdentity g ty r j) :
    ∃ s, ty j false ∧ FinrankIdentityConditionGrindRole g ty D (valuationStrictBound g D s j) s ∨ ty j true ∧ FinrankIdentityConditionGrindRole g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : FinrankIdentity g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [FinrankIdentityConditionGrindRole, valuationStrictBound, (Nat.lt_of_succ_le l).ne, q, FinrankIdentity] at h ⊢; grind⟩
    · exact i (by omega) q
end
def selImpl {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {submoduleSubmonoidEnd : Type} [Fintype submoduleSubmonoidEnd] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : submoduleSubmonoidEnd ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F)

def IdealSpanGrindRole (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def MvPowerSeriesDvdDiagonal (y : J) : Prop := ∃ s, FinrankIdentityConditionGrindRole g (IdealSpanGrindRole c) D y s
def constantCoeffMemSubalgebra (y : J) : J := if h : MvPowerSeriesDvdDiagonal g D c y then (valuationStrictBound g D h.choose)⁻¹ y else y
def FiniteDimensionalAdjoin (b : Bool) (y : J) : Prop := cond b (FinrankIdentityConditionGrindRole g (IdealSpanGrindRole c) D y (.last D)) (IdealSpanGrindRole c y true ∧ ¬ ∃ s, FinrankIdentityConditionGrindRole g (IdealSpanGrindRole c) D y s)
def degreeEqValuation (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def valuationLtOneOptSumUnivFive (v : J → F) (b : Bool) (y : J) : F :=
  cond b (adjoinEqTop (IdealSpanGrindRole c y true) * v y) (selImpl (FinrankIdentityConditionGrindRole g (IdealSpanGrindRole c) D y) fun s => v ((valuationStrictBound g D s)⁻¹ y))
def comapIdentity (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (adjoinEqTop (IdealSpanGrindRole c y true ∨ FiniteDimensionalAdjoin g D c true y)) fun i => Fin.cases (motive := fun _ => F) (adjoinEqTop (FiniteDimensionalAdjoin g D c i.1 y))
    (fun j => if FiniteDimensionalAdjoin g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else valuationLtOneOptSumUnivFive g D c (degreeEqValuation e₄ c · j) i.1 y) i.2
def finrankIdentityGrindRole (n : ℕ) (b : Bool) (y : J) : Fin n → F := valuationLeOne n (finrankLeMinpoly (FiniteDimensionalAdjoin g D c b) y)

variable {g D c}
lemma not_ideal_span {y} (a : IdealSpanGrindRole c y false) : ¬ IdealSpanGrindRole c y true := fun b => by simpa using a.2.symm.trans b.2
lemma ideal_span_grind_role {y} (h : MvPowerSeriesDvdDiagonal g D c y) : IdealSpanGrindRole c (constantCoeffMemSubalgebra g D c y) false := by
  simp only [constantCoeffMemSubalgebra, dif_pos h]; exact h.choose_spec.1
lemma y_eq_z_grind_role {y z} (h : MvPowerSeriesDvdDiagonal g D c y) (h' : MvPowerSeriesDvdDiagonal g D c z) (e : constantCoeffMemSubalgebra g D c y = constantCoeffMemSubalgebra g D c z) : y = z := by
  simp only [constantCoeffMemSubalgebra, dif_pos h, dif_pos h'] at e
  rw [r_identity_grind_role h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma x_identity_grind_role {x} (h : IdealSpanGrindRole c x false) : ∃ y, MvPowerSeriesDvdDiagonal g D c y ∧ constantCoeffMemSubalgebra g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, FinrankIdentityConditionGrindRole g (IdealSpanGrindRole c) D (valuationStrictBound g D s x) s := by
    by_cases f : FinrankIdentity g (IdealSpanGrindRole c) D x
    · exact ⟨.last D, by simp [FinrankIdentityConditionGrindRole, valuationStrictBound, h, f]⟩
    · exact (exists_absurd_succ le_rfl f).imp fun s k => (k.resolve_right fun k => not_ideal_span h k.1).2
  have k' : MvPowerSeriesDvdDiagonal g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [constantCoeffMemSubalgebra, dif_pos k', r_identity_grind_role k'.choose_spec k (.inl rfl)]; simp⟩
lemma if_pos_dif_pos_eq (v : J → F) (y) : valuationLtOneOptSumUnivFive g D c v false y = if MvPowerSeriesDvdDiagonal g D c y then v (constantCoeffMemSubalgebra g D c y) else 0 := by
  by_cases h : MvPowerSeriesDvdDiagonal g D c y
  · rw [if_pos h, constantCoeffMemSubalgebra, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma ideal_span_identity_grind_role (v : J → F) (y) : valuationLtOneOptSumUnivFive g D c v true y = if IdealSpanGrindRole c y true then v y else 0 := by
  by_cases t : IdealSpanGrindRole c y true <;> simp [valuationLtOneOptSumUnivFive, t]
lemma ideal_span_iff_matching_transfer (y) : FiniteDimensionalAdjoin g D c true y ↔ MvPowerSeriesDvdDiagonal g D c y ∧ ¬ IdealSpanGrindRole c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, not_ideal_span (by simpa [valuationStrictBound] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma ideal_span_iff_grind_role (y) : FiniteDimensionalAdjoin g D c false y ↔ IdealSpanGrindRole c y true ∧ ¬ MvPowerSeriesDvdDiagonal g D c y := .rfl
lemma comap_identity_iff_ideal_span (ν : Bool → J → Fin n → F) (y) : comapIdentity g D e₄ e₅ c ν y none = 1 ↔ IdealSpanGrindRole c y true ∨ MvPowerSeriesDvdDiagonal g D c y :=
  p_iff.trans (by rw [ideal_span_iff_matching_transfer]; tauto)

structure InlRoleUniqGrindData (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (μ : J → J) : Prop where
  fderivIdentityInl : ∀ y, c (y, .inl true) = 1 → InlInrCondition (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, InlInrCondition (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma exists_grind (h : RangeRenaming fun j k => c (j, k)) : ∃ μ, InlRoleUniqGrindData c μ := by
  choose! μ m1 prodEqMul maxLeMaxRightMap using h
  exact ⟨μ, m1, prodEqMul, maxLeMaxRightMap⟩

namespace InlRoleUniqGrindData
variable {μ : J → J} (h : InlRoleUniqGrindData c μ)
include h
lemma ideal_span_matching_transfer {y b} (a : IdealSpanGrindRole c y b) : IdealSpanGrindRole c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.fderivIdentityInl y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma inr_iff_grind_role {y b} (z) (a : IdealSpanGrindRole c y b) (a' : IdealSpanGrindRole c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.fderivIdentityInl y a.1).2.2⟩
lemma fderiv_identity {y b} (a : IdealSpanGrindRole c y b) : μ (μ y) = y :=
  ((h.inr_iff_grind_role _ (h.ideal_span_matching_transfer a) (by simpa)).1 fun j => ((h.inr_iff_grind_role _ a (h.ideal_span_matching_transfer a)).2 rfl j).symm).symm
lemma finrank_le_ncard (b) : #{y | IdealSpanGrindRole c y b} ≤ #{y | IdealSpanGrindRole c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.ideal_span_matching_transfer (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.fderiv_identity (y := y) (b := b) (by simpa using a), e, h.fderiv_identity (b := b) (by simpa using a')]
lemma ideal_span_card_bij_eq : #{y | FiniteDimensionalAdjoin g D c true y} = #{y | FiniteDimensionalAdjoin g D c false y} := by
  have a : #{y | MvPowerSeriesDvdDiagonal g D c y} = #{y | IdealSpanGrindRole c y false} := card_bij (fun y _ => constantCoeffMemSubalgebra g D c y)
    (by simpa using fun y => ideal_span_grind_role) (by simpa using fun y h z => y_eq_z_grind_role h) (by simpa using fun y => x_identity_grind_role)
  have b := card_filter_add_card_filter_not (s := {y | MvPowerSeriesDvdDiagonal g D c y}) (IdealSpanGrindRole c · true)
  have b' := card_filter_add_card_filter_not (s := {y | IdealSpanGrindRole c y true}) (MvPowerSeriesDvdDiagonal g D c)
  have := h.finrank_le_ncard true; have := h.finrank_le_ncard false
  simp only [filter_filter, ideal_span_iff_matching_transfer, ideal_span_iff_grind_role, and_comm (a := MvPowerSeriesDvdDiagonal g D c _) (b := IdealSpanGrindRole c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma mv_polynomial_le_finrank {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | FiniteDimensionalAdjoin g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.ideal_span_card_bij_eq ▸ H)
  have a : FinrankIdentityConditionGrindRole .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [FinrankIdentityConditionGrindRole, valuationStrictBound, Fin.val_last, ite_true] at a
  refine (finrank_bound_grind_role _ _ hi a.2.1).2.1 ⟨a.1, b.1, finrank_bound_grind_role _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := exists_absurd_succ le_rfl f
  exact f.elim (fun f => not_ideal_span f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma comap_identity_le_inl (ν : Bool → J → Fin n → F) :
    2 * wt (comapIdentity g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | FiniteDimensionalAdjoin g D c true y} := by
  have a : wt (comapIdentity g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((p_iff.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | IdealSpanGrindRole c y true} {y | FiniteDimensionalAdjoin g D c true y})
  have b : #{y | IdealSpanGrindRole c y true} + #{y | IdealSpanGrindRole c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => not_ideal_span b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.finrank_le_ncard true
  simp only [Bool.not_true] at this
  omega

def IdealSpanCardCondition (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (μ : J → J) (y z : J) : Prop :=
  MvPowerSeriesDvdDiagonal g D c y ∧ z = μ (constantCoeffMemSubalgebra g D c y) ∨ ¬ MvPowerSeriesDvdDiagonal g D c y ∧ ¬ IdealSpanGrindRole c z true ∧ finrankLeMinpoly (FiniteDimensionalAdjoin g D c false) y = finrankLeMinpoly (FiniteDimensionalAdjoin g D c true) z
lemma comap_identity_iff_grind_role (hk : card J < 2 ^ n) {y z} (a : IdealSpanGrindRole c y true ∨ MvPowerSeriesDvdDiagonal g D c y) (b : IdealSpanGrindRole c z true ∨ MvPowerSeriesDvdDiagonal g D c z) :
    (∀ i, comapIdentity g D e₄ e₅ c (finrankIdentityGrindRole g D c n) y (some (false, i)) = comapIdentity g D e₄ e₅ c (finrankIdentityGrindRole g D c n) z (some (true, i))) ↔
      IdealSpanCardCondition g D c μ y z := by
  have v : ∀ S j, normedFieldEqNorm (valuationLeOne n (finrankLeMinpoly S j)) = finrankLeMinpoly (J := J) S j := fun S j => k_identity ((card_le_univ _).trans_lt hk)
  simp only [IdealSpanCardCondition, comapIdentity, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, if_pos_dif_pos_eq, ideal_span_identity_grind_role,
    ideal_span_iff_matching_transfer, ideal_span_iff_grind_role]
  have := fun k : MvPowerSeriesDvdDiagonal g D c y => h.ideal_span_matching_transfer (ideal_span_grind_role k)
  have := fun k : MvPowerSeriesDvdDiagonal g D c y => h.inr_iff_grind_role z (ideal_span_grind_role k)
  by_cases p : MvPowerSeriesDvdDiagonal g D c y <;> by_cases p' : IdealSpanGrindRole c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, degreeEqValuation, extend_iff, finrankIdentityGrindRole, ← funext_iff (β := fun _ : Fin n => F), ← injective_in_proof.eq_iff, v] <;> grind

theorem card_le_factorial (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, NameSpanChartKindData (comapIdentity g D e₄ e₅ c (finrankIdentityGrindRole g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, InlInrCondition (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, valuationLtOneOptSumUnivFive g D c v false y = valuationLtOneOptSumUnivFive g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : IdealSpanGrindRole c y true ∨ MvPowerSeriesDvdDiagonal g D c y) =>
    show ∃ z, (IdealSpanGrindRole c z true ∨ MvPowerSeriesDvdDiagonal g D c z) ∧ IdealSpanCardCondition g D c μ y z from by
      by_cases p : MvPowerSeriesDvdDiagonal g D c y
      · exact ⟨_, .inl (h.ideal_span_matching_transfer (ideal_span_grind_role p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := n_identity_arg_comp (S := FiniteDimensionalAdjoin g D c true)
          ((card_lt_card_equiv_fin_lt ((ideal_span_iff_grind_role y).2 ⟨by tauto, p⟩)).trans_eq h.ideal_span_card_bij_eq.symm)
        exact ⟨z, .inr ((ideal_span_iff_matching_transfer z).1 b).1, .inr ⟨p, ((ideal_span_iff_matching_transfer z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : MvPowerSeriesDvdDiagonal g D c y) => h.ideal_span_matching_transfer (ideal_span_grind_role k)
  have t3Impl := fun y (k : MvPowerSeriesDvdDiagonal g D c y) => h.fderiv_identity (ideal_span_grind_role k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if IdealSpanGrindRole c y true ∨ MvPowerSeriesDvdDiagonal g D c y then π y else y :=
    ⟨.ofBijective (fun y => if IdealSpanGrindRole c y true ∨ MvPowerSeriesDvdDiagonal g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := y_eq_z_grind_role (g := g) (D := D) (c := c) (y := y) (z := z)
        have := ideal_span_iff_grind_role (g := g) (D := D) (c := c) y; have := ideal_span_iff_grind_role (g := g) (D := D) (c := c) z
        have := t3Impl y; have := t3Impl z; have := i_eq_j (S := FiniteDimensionalAdjoin g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold IdealSpanCardCondition at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (comap_identity_iff_ideal_span e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [comap_identity_iff_ideal_span] at a b
    have := p1 y a; have := p2 y a; have := i_eq_j (S := FiniteDimensionalAdjoin g D c true) (i := z) (j := π y)
    have := ideal_span_iff_matching_transfer (g := g) (D := D) (c := c) z; have := ideal_span_iff_matching_transfer (g := g) (D := D) (c := c) (π y)
    rw [h.comap_identity_iff_grind_role e₄ e₅ hk a b, hπ, if_pos a]; unfold IdealSpanCardCondition at *; grind
  simp only [if_pos_dif_pos_eq, ideal_span_identity_grind_role, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : MvPowerSeriesDvdDiagonal g D c y => H _ _ (h.fderivIdentityInl _ (ideal_span_grind_role k).1)
    unfold IdealSpanCardCondition at *; grind
  have k : ∀ y, IdealSpanGrindRole c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := x_identity_grind_role (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold IdealSpanCardCondition at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.ideal_span_matching_transfer (b := true) ⟨t.1, by simp [b]⟩), h.fderiv_identity (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end InlRoleUniqGrindData

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
