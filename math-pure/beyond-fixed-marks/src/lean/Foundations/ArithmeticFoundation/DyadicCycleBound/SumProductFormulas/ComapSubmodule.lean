-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.PowersetSingle
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.OffIdentity
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraLast

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma exp_bound_identity_comap_submodule (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, CompCondition (y · c i)) (hd : ∀ i, CompCondition (ad · i)) :
    ∃ Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame, SubalgebraVal (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, normedFieldEqNorm (y (x g) c) ≤ m) →
        Θ x = expBound H D vr fun g c => normedFieldEqNorm (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : BinaryVector T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, primrecGtRange vr n j < 2 ^ w := fun n hn j =>
    (card_bound_add_monoid_algebra_last vr hn j).trans_lt (by simpa using hm)
  let off := primrecGtRange vr fun (_ : BinaryVector T) _ => D
  have sumsImpl := sum_gt_powerset_single (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).support_eq_algebra_map Sum.inl) fun _ _ => CompCondition.exists_arithmetic_abelian_heights _
  have submoduleSubmoduleMembership := subalgebra_in_proof_powerset_single (T := T) (submodule_gt fun j : Fin (r + 1) =>
    submodule_gt_off (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => CompCondition.exists_arithmetic_abelian_heights _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := off_identity (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => CompCondition.exists_arithmetic_abelian_heights _)
    (fun i => (hd i).support_eq_algebra_map Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, matrix_in_proof_add_bound.mono (elim_gt_arg_tag (matrix_identity_arg_tag sumsImpl (matrix_identity_arg_tag submoduleSubmoduleMembership hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => normedFieldEqNorm (y (x g) c)
  let b₀ : BinaryVector T → B → F := fun _ p => valuationLeOne w (primrecGtRange vr n p.1) p.2
  have hb : ∀ g j, normedFieldEqNorm (fun i => b₀ g (j, i)) = primrecGtRange vr n j := fun g j => k_identity (small n hy j)
  have hEnc : ∀ b : BinaryVector T → B → F, (∀ j g, normedFieldEqNorm (fun i => b g (j, i)) = primrecGtRange vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (propext_exacts_eq (hEnc b))).trans ((sum_identity_bool _ _).trans ?_)
  simp only [hb, forall_const]
  change adjoinEqTop (AddMonoidAlgebraCondition H D vr n) * _ = ((expBound H D vr n : ℤ) : SubmoduleAddMonoidAlgebraFrame)
  rw [expBound]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [one_identity_equivalence_loc hw, one_mul, e _ (primrecGtRange vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [value_eq_zero_convex_hull_perimeters hw]

structure SubmoduleMonoCondition (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  hSubmoduleGtComapSubmodule : ∀ c, SubmoduleValCondition 1 fun x => (sg c x : SubmoduleAddMonoidAlgebraFrame)
  hInrGt : ∀ c k, SubmoduleValCondition 1 fun x : R ⊕ Unit → F => adjoinEqTop (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  dep_le_pow : ∀ c x, normedFieldEqNorm (nb c x) ≤ m

lemma submodule_eq_arg (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : SubmoduleMonoCondition C R (r + 1) v m) (arg : C → R → BinaryVector T × ι) (ad : Fin T → ι) :
    ∃ Θ : (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame, SubalgebraVal (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          expBound H D K.var fun g c => normedFieldEqNorm (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : SubmoduleAddMonoidAlgebraFrame) := by
  have powIdentitySignTypeDivLeDivLeft := prod_gt_arg_tag (submodule_gt_prod fun c => submodule_gt_ring (K.hSubmoduleGtComapSubmodule c).lift (arg c))
  have existsMatrixDiagonal := add_gt_powerset_single (submodule_gt fun p : C × Fin v => submodule_gt_ring (κ := BinaryVector T × (ι ⊕ C × Fin v))
    (K.hInrGt p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := exp_bound_identity_comap_submodule (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _
  refine ⟨_, matrix_in_proof_add_bound.mono (matrix_identity_arg_tag powIdentitySignTypeDivLeDivLeft (elim_gt_arg_tag (matrix_identity_arg_tag existsMatrixDiagonal hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : BinaryVector T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have hEnc : ∀ b : BinaryVector T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (propext_exacts_eq (hEnc b))).trans ((sum_identity_bool _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.dep_le_pow c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def SubmoduleMonoCondition.comapSubmodule {C' : Type} (K : SubmoduleMonoCondition C R r v m) (f : C' → C) : SubmoduleMonoCondition C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.hSubmoduleGtComapSubmodule _, fun _ => K.hInrGt _,
    fun _ => K.dep_le_pow _⟩

omit [Val] in
theorem val_eq_finsupp_comap_submodule {V : Val} {s α : ℕ} {I : Type} {Φ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : SubmoduleMonoCondition (@MatrixOverCondition V) (@NumberFieldFinrankConditionVal V) (r + 1) v m) (hK : ∀ f x, @MatrixOverCondition.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((normedFieldEqNorm (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @StarCastGtCondition V _ _ _ s α Φ) : ∃ Ψ : I → (BinaryVector T → ι → F) → ℤ,
      @StarCastGtCondition Val.aevalEqZeroSValid _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : SubmoduleAddMonoidAlgebraFrame)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * comapBoundZeroLeOneLe H (r + 1) (normEqCastGt (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.aevalEqZeroSValid
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨carrierInProof, hCarrierBound, e⟩ := submodule_eq_arg hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.comapSubmodule rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (BinaryVector T → ι → F) → (BinaryVector T → A → F) → BinaryVector T → C → @NumberFieldFinrankConditionVal V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    expBound H D (fun c => K.var (rel c)) fun g c => normedFieldEqNorm (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      matrix_in_proof_add_bound.mono (elim_gt_arg_tag hCarrierBound) ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have statement_eq_proof_type : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [statement_eq_proof_type, SubmoduleMonoCondition.comapSubmodule]
  · rw [← hΦ, hΘ, mul_sum, comapBoundZeroLeOneLe, coeff_sum_identity, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (finsupp_eq_exp_bound hH _ _ _).symm

end
end ArithmeticProofFramework.DyadicCycleBound.NormedAddCommGroupNormedSpaceOffIdentity
