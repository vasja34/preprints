-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ActUse
import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)

noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

lemma card_bound_sum_product_formulas (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma SubmoduleCard.submodule_bound_card_bound {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (grpOverEqSpan : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → normedFieldEqNorm (fun b => x (σ x p, grpOverEqSpan b)) ≤ normedFieldEqNorm fun b => x (σ x q, grpOverEqSpan b)) ∧
    SubmoduleCard (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := exists_submodule_submodule (τ := τ) grpOverEqSpan (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => normedFieldEqNorm fun b => x (o q, grpOverEqSpan b)) (o.symm.strictMono l).le, ?_⟩
  have hp := submodule_in_proof_submodule (J := Bool × Fin (n + 1)) (submoduleSubmonoidEnd := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_card ((submodule_gt_ring h2 ρ).mul (hp.comp fun i => (h1 i).support_eq_algebra_map ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (propext_exacts_eq ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma SubmoduleCard.card_bound_unpair_pair {A C I unpairPair submoduleMatchingTransfer : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype unpairPair] [Fintype submoduleMatchingTransfer] {N q τ : ℕ}
    (equivPerm : A × C ≃ I) (ac : submoduleMatchingTransfer ↪ unpairPair) (h1 : card I * card unpairPair ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × unpairPair → F) → Equiv.Perm I, (∀ (x : I × unpairPair → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (equivPerm (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card submoduleMatchingTransfer) ∧
      SubmoduleCard (N * q ^ 20) fun x (p : I × unpairPair) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × unpairPair) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, submodule_in_proof_const one_gt fun x => one_identity_equivalence_loc (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (equivPerm (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty unpairPair := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card unpairPair ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card submoduleMatchingTransfer ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := card_bound_sum_product_formulas A C
  obtain ⟨σ, s1, s2⟩ := @SubmoduleCard.submodule_bound_card_bound I (unpairPair ⊕ Fin τ) _ (.lift' _ (f1.comp equivPerm.symm.injective)) _ _ _ τ τ .inr (by omega)
  have submatrixEqMul : ∀ a : submoduleMatchingTransfer → F, normedFieldEqNorm (valuationLeOne τ (wt a)) = wt a := fun a => k_identity ((card_le_univ _).trans_lt (by omega))
  let fractionRingAlgebraMap := fun (x : I × unpairPair → F) (p : I × (unpairPair ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (valuationLeOne τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : SubmoduleCard (card I * (card unpairPair + 300 * (card submoduleMatchingTransfer + 1) * (τ + 1))) fractionRingAlgebraMap := by
    refine submodule_in_proof_const (submodule_gt fun p : I => submodule_gt_host
      (submodule_gt_lie_subalgebra_lie_span (fun k => .exists_arithmetic_abelian_heights (.inr (p, .inl k))) fun k => .exists_arithmetic_abelian_heights (.inl (p, k)))
      (submodule_gt_sum (a := fun (x : _ ⊕ _ → F) s => mv_polynomial_identity_sign_type_acc τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => const_gt fun _ => .exists_arithmetic_abelian_heights _) fun t => .exists_arithmetic_abelian_heights (.inr (p, .inr t)))) fun x => propext_exacts_eq ?_
    have : ∀ a : submoduleMatchingTransfer → F, ∑ s, normedFieldEqNorm (mv_polynomial_identity_sign_type_acc τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [sum_fin_eq_sum_range_sum_subset_eq hτ]; rcases a_identity_sparse_compaction (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, fractionRingAlgebraMap, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg normedFieldEqNorm (funext h)).trans (submatrixEqMul _), fun h => congrFun (a_identity_sum_fin_eq_sum_range_extend_injective h)⟩
  refine ⟨fun x => σ (fractionRingAlgebraMap x), fun x c => ?_, ((g1.comp s2).comp (SubmoduleCard.submodule_card_power_estimates fun p : I × unpairPair =>
    SubmoduleCard.submodule_gt_power_estimates (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (fractionRingAlgebraMap x) (equivPerm p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← submatrixEqMul, ← submatrixEqMul fun s => x (σ _ (equivPerm q), ac s)]
      exact s1 (fractionRingAlgebraMap x) (equivPerm p) (equivPerm q) (by change f (equivPerm.symm (equivPerm p)) < f (equivPerm.symm (equivPerm q)); simpa using o)
    · exact congrArg (· + _) ((equivPerm.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card unpairPair + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card unpairPair + 300 * (card submoduleMatchingTransfer + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card unpairPair + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end ArithmeticProofFramework.DyadicCycleBound
