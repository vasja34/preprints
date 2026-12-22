-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.MatchingTransfer.GrindRole

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable [Val]
variable {J submoduleSubmonoidEnd L : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : submoduleSubmonoidEnd ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def heightTransfer (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev HeightTransferSetoidMembership (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma submodule_gt_ideal_span {κ : Type} (ρ : J × (Bool ⊕ submoduleSubmonoidEnd) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (hvImpl : ∀ j, CompCondition (v · j)) (hu : CompCondition u) (ψ : HeightTransferSetoidMembership D → F) : HasSubmoduleBound (8 * 2 ^ heightTransfer D) fun z => adjoinEqTop (z o =
      ψ ((FinrankIdentityConditionGrindRole g (IdealSpanGrindRole fun p => z (ρ p)) D y, fun s => v z ((valuationStrictBound g D s)⁻¹ y)), IdealSpanGrindRole (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, CompCondition f → MvPolynomialInlCarrier 1 f := fun ⟨i, φ, h⟩ => funext h ▸ MvPolynomialInlCarrier.ack_membership i φ
  have t : ∀ j, MvPolynomialInlCarrier 2 fun z : κ → F => IdealSpanGrindRole (fun p => z (ρ p)) j := fun j => (MvPolynomialInlCarrier.exists_arithmetic_abelian_heights _).star_identity (.exists_arithmetic_abelian_heights _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (pow_gt_finrank_identity g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have elimPos := card_gt_grind_role fun s => (f s ((valuationStrictBound g D s)⁻¹ y)).star_identity (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (elimPos.star_identity (card_gt_grind_role fun s => l (hvImpl ((valuationStrictBound g D s)⁻¹ y))) Prod.mk).star_identity
    ((t y).star_identity ((l (hvImpl y)).star_identity (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact submodule_submodule_card_sum_fin_eq_sum_range_extend_injective (((MvPolynomialInlCarrier.exists_arithmetic_abelian_heights o).star_identity view fun a b => adjoinEqTop (a = b)).mono (by simp [heightTransfer]; omega))

def HeightTransferSetoidMembership.FiniteDimensionalAdjoin {D : ℕ} (b : Bool) (p : HeightTransferSetoidMembership D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def HeightTransferSetoidMembership.valuationLtOneOptSumUnivFive {D : ℕ} (b : Bool) (p : HeightTransferSetoidMembership D) : F := cond b (adjoinEqTop (p.2.1 true) * p.2.2.1) (selImpl p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ submoduleSubmonoidEnd) → ι) (ρ' : J × L → ι)

lemma submodule_card_setoid_membership : SubmoduleCard (card (Bool × J) * (8 * 2 ^ heightTransfer D))
    fun (z : ι → F) (p : Bool × J) => adjoinEqTop (FiniteDimensionalAdjoin g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.aevalEqZeroSValid
  exact submodule_in_proof_const (submodule_gt fun p : Bool × J => submodule_gt_ideal_span g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => adjoinEqTop (u.FiniteDimensionalAdjoin p.1)) fun z => propext_exacts_eq funext_iff

lemma card_gt_add_bound (hk : card J < 2 ^ n) (r : Bool × J → ι) : SubmoduleCard (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => valuationLeOne n (add_bound_sum_product_formulas (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.aevalEqZeroSValid
  refine submodule_in_proof_const (submodule_gt fun b => submodule_gt_add_bound (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .exists_arithmetic_abelian_heights _) fun _ _ => .exists_arithmetic_abelian_heights _) fun z => propext_exacts_eq ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact k_identity ((card_le_univ _).trans_lt hk),
    fun h => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective h)⟩

def setoidMembership (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : SubmoduleSlotsIdle (t + 1) L → F :=
  Sum.elim (comapIdentity g D e₄ e₅ c ν j) fun p => valuationLtOneOptSumUnivFive g D c (fun y => z (y, p.2)) p.1 j

lemma submodule_gt_setoid_membership (r : Bool → J → Fin n → ι) : SubmoduleCard (card (J × SubmoduleSlotsIdle (t + 1) L) * (8 * 2 ^ heightTransfer D))
    fun (z : ι → F) (p : J × SubmoduleSlotsIdle (t + 1) L) =>
      setoidMembership g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.aevalEqZeroSValid
  let κ := ι ⊕ J × SubmoduleSlotsIdle (t + 1) L
  refine submodule_in_proof_const (submodule_gt ?_) fun z => propext_exacts_eq funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact submodule_gt_ideal_span g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => adjoinEqTop (u.2.1 true ∨ u.FiniteDimensionalAdjoin true)
  · refine i.cases (submodule_gt_ideal_span g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => adjoinEqTop (u.FiniteDimensionalAdjoin b)) fun j => ?_
    exact submodule_gt_ideal_span g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => extend_gt e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (extend_gt e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.FiniteDimensionalAdjoin b then u.2.2.2 else u.valuationLtOneOptSumUnivFive b
  · exact submodule_gt_ideal_span g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .exists_arithmetic_abelian_heights (.inl (ρ' (y, i.2)))) (.const 0)
      (HeightTransferSetoidMembership.valuationLtOneOptSumUnivFive i.1)

lemma elim_gt_setoid_membership [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × SubmoduleSlotsIdle (t + 1) L → F) → SubmoduleAddMonoidAlgebraFrame} (h : HasSubmoduleBound s Φ) :
    HasSubmoduleBound (card J * (50 * 2 ^ heightTransfer D * (n + card (SubmoduleSlotsIdle (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      setoidMembership g D e₄ e₅ (fun p => z (ρ p)) (finrankIdentityGrindRole g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (submodule_card_setoid_membership g D ρ).use ((card_gt_add_bound hk Sum.inr).use
    ((submodule_gt_setoid_membership g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (submodule_gt_ring h (Sum.map (fun i => .inl (.inl i)) id))))
  refine submodule_in_proof_arg_comp (submodule_in_proof_const f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, p_iff]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have l2_impl : 1 ≤ 2 ^ heightTransfer D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ heightTransfer D = a, card (SubmoduleSlotsIdle (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l2_impl
    ring_nf
    omega

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
