-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ArithmeticAction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {Q J B J' submoduleSubmonoidEnd Kv : Type} {j : ℕ}

def matrixEqFinitePlace (t : Fin j → F) : SnocLast (Fin j ⊕ submoduleSubmonoidEnd) Kv → F ⊕ SnocLast submoduleSubmonoidEnd Kv :=
  Sum.elim (Sum.elim (fun b => .inr (.inl (.inl b))) (Sum.elim (fun s => .inl (t s)) fun k => .inr (.inl (.inr k))))
    fun v => .inr (.inr v)

lemma prod_identity_matrix_eq_finite_place [Fintype Q] [Fintype B] (powEqHasAntidiagonal : Q → B) (tg : Q → Fin j → F) (pl : Q → J → J')
    (h1 : ∀ q q', powEqHasAntidiagonal q = powEqHasAntidiagonal q' → tg q = tg q' → q = q') (h2 : ∀ q, (pl q).Injective)
    (z : Q × J × SnocLast submoduleSubmonoidEnd Kv → F) (z' : B × J' × SnocLast (Fin j ⊕ submoduleSubmonoidEnd) Kv → F)
    (hz : ∀ q i c, z' (powEqHasAntidiagonal q, pl q i, c) = (matrixEqFinitePlace (tg q) c).elim id fun c => z (q, i, c))
    (h0 : ∀ b i', z' (b, i', arithmeticActionImpl) = 1 → ∃ q i, powEqHasAntidiagonal q = b ∧ pl q i = i') :
    ∏ b, prImpl (fun p => z' (b, p)) = ∏ q, prImpl fun p => z (q, p) := by
  rw [← Fintype.prod_fiberwise powEqHasAntidiagonal]
  refine prod_congr rfl fun b _ => ?_
  have hz' : ∀ (q : {q // powEqHasAntidiagonal q = b}) i c,
      z' (b, pl q i, c) = (matrixEqFinitePlace (tg q) c).elim id fun c => z (q, i, c) := by
    rintro ⟨q, rfl⟩; exact hz q
  refine prod_identity_deduction (I := fun _ => J) (fun q : {q // powEqHasAntidiagonal q = b} => fun p => z (q, p)) _ (fun q => pl q)
    (fun i' m => ?_) fun q i _ => ⟨fun _ => hz' .., fun _ => hz' .., fun q' i' m => ?_,
      fun i' _ => ⟨fun e => h2 _ e, ?_⟩⟩
  · obtain ⟨q, i, rfl, rfl⟩ := h0 b i' m
    exact ⟨⟨q, rfl⟩, i, (hz q i arithmeticActionImpl).symm.trans m, rfl⟩
  · refine Subtype.ext (h1 _ _ (q.2.trans q'.2.symm) (funext fun s => ?_))
    exact (hz' q i _).symm.trans ((m.2.2 (.inl s)).trans (hz' q' i' _))
  · simp [hz', matrixEqFinitePlace]

lemma elim_eq_prod_matrix_eq_finite_place [Fintype Q] [Fintype J] {κ N : ℕ} (hκ : κ ≤ j) (hN : 2 ^ (j - κ) * card J ≤ N) :
    ∃ (m : ℕ) (ρ : Fin m × Fin N × SnocLast (Fin j ⊕ submoduleSubmonoidEnd) Kv → F ⊕ Q × J × SnocLast submoduleSubmonoidEnd Kv),
      2 ^ j * m ≤ 2 ^ κ * card Q + 2 ^ j ∧
      ∀ z : Q × J × SnocLast submoduleSubmonoidEnd Kv → F, ∏ b, prImpl (fun p => (ρ (b, p)).elim id z) = ∏ q, prImpl fun p => z (q, p) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [Nat.add_sub_cancel_left] at hN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin (card Q / 2 ^ i + 1) × Fin (2 ^ i)) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (2 ^ i) × J) (β := Fin N) (by simpa using hN)
  let E : Q × J → Fin (card Q / 2 ^ i + 1) × Fin N := fun p => ((e p.1).1, e' ((e p.1).2, p.2))
  have hE : E.Injective := fun p p' h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    obtain ⟨b1_impl, b2_impl⟩ := Prod.ext_iff.1 (e'.injective b)
    exact Prod.ext (e.injective (Prod.ext a b1_impl)) b2_impl
  let tg : Q → Fin (κ + i) → F := fun q => valuationLeOne (κ + i) (e q).2
  have hlt : ∀ s : Fin (2 ^ i), normedFieldEqNorm (valuationLeOne (κ + i) s) = s :=
    fun s => k_identity (s.2.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  let ρ : Fin (card Q / 2 ^ i + 1) × Fin N → SnocLast (Fin (κ + i) ⊕ submoduleSubmonoidEnd) Kv → F ⊕ Q × J × SnocLast submoduleSubmonoidEnd Kv :=
    Function.extend E (fun p c => (matrixEqFinitePlace (tg p.1) c).map id fun c => (p.1, p.2, c)) fun _ _ => .inl 0
  refine ⟨_, fun p => ρ (p.1, p.2.1) p.2.2, ?_, fun z => ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ κ) (Nat.mul_div_le (card Q) (2 ^ i))
    rw [mul_add, mul_one, pow_add, mul_assoc]; omega
  refine prod_identity_matrix_eq_finite_place (fun q => (e q).1) tg (fun q i => e' ((e q).2, i))
    (fun q q' a b => e.injective (Prod.ext a (Fin.ext ?_))) (fun q i i' h => (Prod.ext_iff.1 (e'.injective h)).2) z
    (fun p => (ρ (p.1, p.2.1) p.2.2).elim id z) (fun q i c => ?_) fun b i' m => ?_
  · rw [← hlt, ← hlt (e q').2]; exact congrArg normedFieldEqNorm b
  · show (ρ (E (q, i)) c).elim id z = _
    simp only [ρ, hE.extend_apply]
    cases matrixEqFinitePlace (tg q) c <;> rfl
  · by_contra n
    have : ρ (b, i') = fun _ => .inl 0 := Function.extend_apply' _ _ _ fun ⟨p, h⟩ => n ⟨p.1, p.2, Prod.ext_iff.1 h⟩
    simp only [this] at m
    exact zero_ne_one m

end
end ArithmeticProofFramework.DyadicCycleBound.IntermediateFieldSubmoduleRangeData
