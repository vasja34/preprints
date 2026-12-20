-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.PostCarrier

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J P P' C Kv tupleMvPolynomialIdentity I : Type} [Fintype J] {s b T : ℕ}

section
variable {O G : Type} {Ψ : O → Option (G × P)} (ρ : P ↪ P')

def rename (Ψ : O → Option (G × P)) (o : O) : Option (G × P') := (Ψ o).map (Prod.map id ρ)

lemma rename_iff {o : O} {g : G} {p' : P'} : rename ρ Ψ o = some (g, p') ↔ ∃ p, Ψ o = some (g, p) ∧ ρ p = p' := by
  unfold rename
  rcases Ψ o with _ | ⟨g', p⟩
  · simp
  · simp only [Option.map_some, Prod.map, id, Option.some.injEq, Prod.mk.injEq]; grind

lemma PlaceConditionAddGtCard.rename (h : PlaceConditionAddGtCard Ψ) : PlaceConditionAddGtCard (rename ρ Ψ) := by
  rintro a b ⟨g, p⟩ e e'
  obtain ⟨p, e1, rfl⟩ := (rename_iff ρ).1 e
  obtain ⟨p', e2, e3Impl⟩ := (rename_iff ρ).1 e'
  exact h _ _ _ e1 (ρ.injective e3Impl ▸ e2)

variable [Fintype O] (v : O → F) (g : G)
lemma rename_identity_rename (p : P) : valuationStrictBound (rename ρ Ψ) v (g, ρ p) = valuationStrictBound Ψ v (g, p) := sum_identity_eq_add_gt_card fun _ => by simp [rename_iff]
lemma rename_eq_zero_rename {p' : P'} (h : ¬ ∃ p, ρ p = p') : valuationStrictBound (rename ρ Ψ) v (g, p') = 0 :=
  value_eq_zero_add_gt_card fun _ e => h (((rename_iff ρ).1 e).imp fun _ => And.right)
end

lemma ValuationConditionInlCondition.rename [Fintype P'] [Fintype C] [Fintype Kv] {ValuationCondition : (BinaryVector T × J → C → F) → Prop}
    {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ) (ρ : P ↪ P') :
    ValuationConditionInlCondition Kv (s + card P' * (card C + card Kv)) ValuationCondition fun c => rename ρ (Ψ c) := by
  have h1 := arg_rel_gt (f := fun (y : (J ⊕ P') × (C ⊕ Kv) → F) (i : (J ⊕ P) × (C ⊕ Kv)) => y (i.1.map id ρ, i.2))
    h fun _ => CompCondition.exists_arithmetic_abelian_heights _
  have h2 := matrix_in_proof_add_bound.loc (T := T) (submodule_gt fun i : P' × (C ⊕ Kv) => submodule_gt_arg_comp (ι := (J ⊕ P') × (C ⊕ Kv))
    (CompCondition.exists_arithmetic_abelian_heights (.inr i.1, i.2)) (CompCondition.exists_arithmetic_abelian_heights (.inr i.1, i.2)) (CompCondition.exists_arithmetic_abelian_heights (.inr i.1, i.2))
    fun u _ _ => (¬ ∃ p, ρ p = i.1) → u = 0)
  refine submodule_arg (matrix_identity_arg_tag h1 h2) (by simp) fun x => ?_
  simp only [prod_identity, mul_identity_tactic_sign_type, Sum.map_inl, Sum.map_inr, id, and_assoc, Prod.forall]
  refine propext_exacts_eq (and_congr_right' ⟨fun H => ⟨fun g p r => (H ..).trans (rename_identity_rename ..), fun g p r n =>
    (H ..).trans (rename_eq_zero_rename ρ _ _ n)⟩, fun H g p r => ?_⟩)
  by_cases n : ∃ p₀, ρ p₀ = p
  · obtain ⟨p, rfl⟩ := n
    exact (H.1 ..).trans (rename_identity_rename ..).symm
  · exact (H.2 g p r n).trans (rename_eq_zero_rename ρ _ _ n).symm

lemma ValuationConditionInlCondition.valuation_condition_gt_rename [Fintype P] [Nonempty P] [Fintype I] [Nonempty I] {ValuationCondition : (BinaryVector T × J → Option (Fin b) → F) → Prop}
    {Ψ : (BinaryVector T × J → Option (Fin b) → F) → BinaryVector T × J → Option (BinaryVector T × P)} (h : ValuationConditionInlCondition Kv s ValuationCondition Ψ)
    (ε : tupleMvPolynomialIdentity ↪ I × Kv) : SubalgebraVal (card P * (b + 1) + card I * s) fun x : BinaryVector T → J × Fin b ⊕ (J ⊕ P) × tupleMvPolynomialIdentity → F =>
      adjoinEqTop (ValuationCondition (fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t))) ∧ ∀ g p v, x g (.inr (.inr p, v)) =
        valuationStrictBound (Ψ fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t))) (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  have h1 := fun i : I => arg_rel_gt (f := fun (y : (J × Fin b ⊕ (J ⊕ P) × tupleMvPolynomialIdentity) ⊕ P × Option (Fin b) → F)
    (j : (J ⊕ P) × (Option (Fin b) ⊕ Kv)) => j.2.elim
      (fun t => j.1.elim (fun a => arithmeticActionImpl (fun t => y (.inl (.inl (a, t)))) t) fun p => y (.inr (p, t)))
      fun v => Function.extend ε (fun v' => y (.inl (.inr (j.1, v')))) 0 (i, v)) h (by
      rintro ⟨j, t | v⟩
      · rcases j with a | p
        exacts [t.rec (CompCondition.const 1) fun _ => CompCondition.exists_arithmetic_abelian_heights _, CompCondition.exists_arithmetic_abelian_heights _]
      · exact extend_gt ε (fun v' => Sum.inl (Sum.inr (j, v'))) (i, v))
  refine submodule_arg (card_gt_exists_card_valuation_condition (card_gt_inl_elim_inl h1) (fun x g j => valuationStrictBound (Ψ fun o => arithmeticActionImpl fun t => x o.1 (.inl (o.2, t)))
    (fun o => arithmeticActionImpl (fun t => x o.1 (.inl (o.2, t))) j.2) (g, j.1)) fun x u => ?_) (by simp) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Sum.forall (α := Option (Fin b))]
  constructor
  · intro H
    have H₀ := H (Classical.arbitrary I)
    refine ⟨funext₂ fun g j => (H₀.2 g j.1).1 j.2, H₀.1, fun g p v => ?_⟩
    have := ((H (ε v).1).2 g p).2 (ε v).2
    simpa only [Prod.mk.eta, ε.injective.extend_apply] using this
  · rintro ⟨rfl, h1, h2⟩ i
    refine ⟨h1, fun g p => ⟨fun _ => rfl, fun v => ?_⟩⟩
    by_cases n : ∃ v', ε v' = (i, v)
    · obtain ⟨v', e⟩ := n
      simp only [← e, ε.injective.extend_apply, h2]
    · simp [Function.extend_apply' _ _ _ n, sum_identity_add_gt_card]

lemma p_eq_inl {J' : Type} [Fintype J'] {R : ℕ} (h : 3 * card J' ≤ R) :
    ∃ ρ : PostCarrier J J' ↪ J ⊕ Fin R, ∀ p s, ρ p = .inl s → p = .inl (.inl (.inl s)) := by
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le (α := (J' ⊕ J') ⊕ J') (β := Fin R) (by simp; omega)
  refine ⟨(((Equiv.sumAssoc ..).sumCongr (.refl _)).trans (Equiv.sumAssoc ..)).toEmbedding.trans
    ((Function.Embedding.refl J).sumMap r), ?_⟩
  rintro (((p | p) | p) | p) s <;> simp

theorem exists_log_injective {c₁ : ℕ} (hM : SubalgebraConditionArithmeticAction c₁) : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (BinaryVector T × Fin B × Fin π → Fin b → F) → BinaryVector T × Fin B × Fin π → BinaryVector T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | normedFieldEqNorm (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, normedFieldEqNorm (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → normedFieldEqNorm (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv],
        ∃ Θ : (BinaryVector T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → SubmoduleAddMonoidAlgebraFrame,
        SubalgebraVal (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : BinaryVector T × Fin B × Fin π | normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : BinaryVector T × Fin B × Fin π, normedFieldEqNorm (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = adjoinEqTop (∀ g p v, x g (.inr (.inr p, v)) = existsMatrixFull (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) := by
  obtain ⟨c, h⟩ := aeval_identity_post_carrier hM
  refine ⟨3 * c + 6, fun T B π q b R hq hB hb hT h1 h2 hR hR' => ?_⟩
  obtain ⟨J', _, ValuationCondition, Ψ, a1, a2, a3⟩ := h T B π q b hq hB hb hT h1 h2
  obtain ⟨ρ, hρ⟩ := p_eq_inl (J := Fin B × Fin π) (J' := J') (R := R) (Nat.le_of_mul_le_mul_left (c := q)
    (by nlinarith [Nat.zero_le ((Nat.log 2 q + 1) * B * (B * π))]) hq)
  let ψ := fun (k : BinaryVector T × Fin B × Fin π → Fin b → F) o =>
    (rename ρ (Ψ fun o => arithmeticActionImpl (k o)) o).getD (o.1, .inl o.2)
  have hψ : ∀ k : BinaryVector T × Fin B × Fin π → Fin b → F, (∀ o, Ψ (fun o => arithmeticActionImpl (k o)) o ≠ none) → ∀ o p,
      ψ k o = p ↔ rename ρ (Ψ fun o => arithmeticActionImpl (k o)) o = some p := fun k hk o p => by
    obtain ⟨p', e⟩ := Option.ne_none_iff_exists'.1 (hk o)
    simp [ψ, rename, e]
  refine ⟨ψ, fun k k1Impl k2Impl => ?_, fun Kv _ => ?_⟩
  · obtain ⟨-, i, t, key⟩ := a2 k k1Impl k2Impl
    refine ⟨fun o o' e => i.rename ρ _ _ _ ((hψ k t _ _).1 e) ((hψ k t _ _).1 rfl), fun o g p e => ?_⟩
    obtain ⟨p', e1, e2⟩ := (rename_iff ρ).1 ((hψ k t _ _).1 e)
    exact key o g p (hρ _ _ e2 ▸ e1)
  have finsuppStrictBound : T + 1 ≤ (T + 1) ^ 4 := Nat.le_self_pow (by simp) _
  generalize (T + 1) ^ 4 = w at a3 finsuppStrictBound ⊢
  have hN : 0 < B * π := lt_of_lt_of_le (by positivity) h1
  have : Nonempty (Fin B × Fin π) := Fintype.card_pos_iff.1 (by simpa using hN)
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := Kv) (β := Fin (card Kv / w + 1) × Fin w) (by
    simpa [mul_comm] using (Nat.lt_mul_div_succ (card Kv) (show 0 < w by omega)).le)
  refine ⟨_, matrix_in_proof_add_bound.mono ((a3.rename ρ).valuation_condition_gt_rename ε) ?_, fun x k1Impl k2Impl => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    have b1_impl : (card Kv / w + 1) * w ≤ card Kv + w := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    have b2_impl : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    generalize card Kv / w + 1 = n at b1_impl ⊢
    generalize B * π = N, q ^ 2 = Q, card Kv = v at b1_impl b2_impl hR' ⊢
    calc (N + R) * (b + 1) + n * (c * Q * N * w + (N + R) * (b + 1 + w))
        ≤ Q * (2 * N) * (v + w) + n * (c * Q * N * w + Q * (2 * N) * (2 * w)) := by
          have : N + R ≤ Q * (2 * N) := le_trans (by omega) (Nat.le_mul_of_pos_left _ b2_impl)
          gcongr ?_ * ?_ + n * (_ + ?_ * ?_) <;> omega
      _ = Q * (2 * N) * (v + w) + (c + 4) * Q * N * (n * w) := by ring
      _ ≤ Q * (2 * N) * (v + w) + (c + 4) * Q * N * (v + w) := by gcongr
      _ = (c + 6) * Q * N * (v + w) := by ring
      _ ≤ _ := by gcongr; omega
  · obtain ⟨g, -, t, -⟩ := a2 (fun o t => x o.1 (.inl (o.2, t))) k1Impl k2Impl
    simp only [g, true_and, valuationStrictBound, existsMatrixFull, hψ _ t]

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
