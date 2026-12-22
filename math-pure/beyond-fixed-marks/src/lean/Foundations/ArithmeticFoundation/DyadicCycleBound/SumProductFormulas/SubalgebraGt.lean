-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ConsToNat
import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ComapSubmodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

@[reducible] def Val.subalgebraGt (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (normedFieldEqNorm (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem val_subalgebra_gt {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (hV : V.SubringLamCondition D 0 r)
    (h1 : card V.matrixSumProductFormulas * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @StarCastGtCondition V _ _ _ s α Φ) :
    @StarCastGtCondition (Val.subalgebraGt r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have zXConditionY : (Val.subalgebraGt r b D).ProdCoeSortConditionProdCoeSortLoc V ((Val.subalgebraGt (r + 1) b D).φ (0 : Fin (r + 1))) (consToNat b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => sign_type_eq_p h2 ((hV t).2.2 v)⟩
  exact StarCastGtCondition.size_le_self_pow zXConditionY h1 (Fintype.card_fin _) h

private lemma inr_eq_add_monoid_algebra {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @MatrixOverCondition (Val.subalgebraGt (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      SubmoduleValCondition 1 (fun x => (sg x : SubmoduleAddMonoidAlgebraFrame)) ∧
      (∀ k, SubmoduleValCondition 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => adjoinEqTop (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, normedFieldEqNorm (nb x) ≤ 2 ^ b) ∧ ∀ x, @MatrixOverCondition.ev (Val.subalgebraGt (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((normedFieldEqNorm (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.aevalEqZeroSValid
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : normedFieldEqNorm (valuationLeOne (b + 1) D) = D := k_identity (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => valuationLeOne (b + 1) D, ?_,
      fun k => submodule_gt_arg_comp (ι := R ⊕ Unit) (CompCondition.exists_arithmetic_abelian_heights (.inr ())) (CompCondition.const 0) (CompCondition.const 0)
        fun o _ _ => o = valuationLeOne (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine submodule_in_proof_const (HasSubmoduleBound.val (CompCondition.exists_arithmetic_abelian_heights (.inl 0)) (CompCondition.exists_arithmetic_abelian_heights (.inl 1)) (CompCondition.exists_arithmetic_abelian_heights (.inl 2))
        fun p q o => (s ![p, q, o] : SubmoduleAddMonoidAlgebraFrame)) fun x => ?_
      exact congrArg (fun v => (s v : SubmoduleAddMonoidAlgebraFrame)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [MatrixOverCondition.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then mv_polynomial_identity_sign_type_acc (b + 1) (num x) k else valuationLeOne (b + 1) D k,
      HasSubmoduleBound.val (CompCondition.exists_arithmetic_abelian_heights _) (CompCondition.exists_arithmetic_abelian_heights _) (CompCondition.exists_arithmetic_abelian_heights _) fun g p q => (sg g p q : SubmoduleAddMonoidAlgebraFrame),
      fun k => submodule_gt_arg_comp (ι := R ⊕ Unit) (CompCondition.exists_arithmetic_abelian_heights (.inr ())) (CompCondition.exists_arithmetic_abelian_heights (.inl (.inl 0)))
        (const_gt (a := fun x => num fun t => x (.inl t)) (fun i => (CompCondition.exists_arithmetic_abelian_heights _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else valuationLeOne (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(sum_fin_eq_sum_range_sum_subset_eq b.le_succ _).trans_le (pow_strict_bound _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [MatrixOverCondition.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => mv_polynomial_identity_sign_type_acc (b + 1) (num x) k) = mv_polynomial_identity_sign_type_acc (b + 1) (num x) from rfl, sum_fin_eq_sum_range_sum_subset_eq b.le_succ]; rfl
      · rw [show (fun k => valuationLeOne (b + 1) D k) = valuationLeOne (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem val_eq_finsupp {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (BinaryVector T → ι → F) → SubmoduleAddMonoidAlgebraFrame} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @StarCastGtCondition (Val.subalgebraGt r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (BinaryVector T → ι → F) → ℤ, @StarCastGtCondition Val.aevalEqZeroSValid _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : SubmoduleAddMonoidAlgebraFrame)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * comapBoundZeroLeOneLe H r (normEqCastGt (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.aevalEqZeroSValid
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 c3Impl ofNatCond using inr_eq_add_monoid_algebra (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, k1Impl, k2Impl⟩ := NormedAddCommGroupNormedSpaceOffIdentity.val_eq_finsupp_comap_submodule (r := r) (V := Val.subalgebraGt (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, c3Impl⟩ ofNatCond h
  refine ⟨Ψ, k1Impl.mono ?_ le_rfl fun _ _ => rfl, k2Impl⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end ArithmeticProofFramework.DyadicCycleBound
