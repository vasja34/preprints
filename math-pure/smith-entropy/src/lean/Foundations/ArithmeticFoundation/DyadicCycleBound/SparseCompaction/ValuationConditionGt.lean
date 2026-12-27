-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.ScalarColumnImage
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono
public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.Shift
import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.DataAt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

private lemma ncard_card {W i : ℕ} (h : 2 ^ i ≤ W) : W ≤ 2 ^ i * (W / 2 ^ i + 1) ∧ 2 ^ i * (W / 2 ^ i + 1) ≤ 2 * W := by
  have := Nat.mul_div_le W (2 ^ i)
  exact ⟨(Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le, by rw [mul_add]; omega⟩

theorem valuation_condition_gt : ∃ c, ∀ (T W j κ : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv], card Q ≤ W → κ ≤ j →
    2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    ∃ (Q' : Type) (_ : Fintype Q') (ValuationCondition : (BinaryVector T × Q → F) → Prop) (ν : (BinaryVector T × Q → F) → BinaryVector T × Q → BinaryVector T × Q'),
      2 ^ κ * card Q' ≤ c * (j + 1) ^ 3 * W ∧ (∀ S, 2 ^ κ * wt S ≤ 2 * W * 2 ^ T → ValuationCondition S) ∧
      (∀ S, ValuationCondition S → Set.InjOn (ν S) {p | S p = 1}) ∧
      SubalgebraVal (c * (j + 1) ^ 4 * W * (card Kv + T + 1)) fun x : BinaryVector T → Q ⊕ (Q ⊕ Q') × Kv → F =>
        adjoinEqTop (ValuationCondition (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k, x g (.inr (.inr q, k)) =
          existsMatrixFull (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
            (fun p => x p.1 (.inr (.inl p.2, k))) (g, q)) := by
  obtain ⟨c, c0, dataAt⟩ := CompColTheory.data_at
  obtain ⟨c', con⟩ := is_integral_to_subring
  obtain ⟨C, hC⟩ : ∃ C, C = 11 * c ^ 2 := ⟨_, rfl⟩
  refine ⟨2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4),
    fun T W j κ Q Kv _ _ hQ hκ hW hT => ?_⟩
  obtain ⟨T₁, T₂, ι₁, ι₂, hT₁, hT₂, hsum, cover⟩ := CompColTheory.sum_identity_data_at T
  have hjT : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hT)
  have finrankEqSubmodule : ∀ i ≤ j, 2 ^ i ≤ W := fun i hi => (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  obtain ⟨ha, ha2Impl⟩ := ncard_card (finrankEqSubmodule j le_rfl)
  obtain ⟨ha', hIdealEqHaValuationConditionGt⟩ := ncard_card (finrankEqSubmodule κ hκ)
  have haaImpl : W / 2 ^ j + 1 ≤ W / 2 ^ κ + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos hκ) (Nat.two_pow_pos κ))
  have addBoundCls : ∀ t ≤ T / 2 + 1, 2 ^ t ≤ W / 2 ^ j + 1 := fun t ht => Nat.le_succ_of_le
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (le_trans (by rw [← pow_add]; gcongr) hW))
  generalize W / 2 ^ j + 1 = a, W / 2 ^ κ + 1 = a' at *
  obtain ⟨b, hb⟩ : ∃ b, b = c * (j + 1) := ⟨_, rfl⟩
  have b0Impl : 0 < b := hb ▸ by positivity
  have hBijOnGt : 11 * b ^ 2 = C * (j + 1) ^ 2 := by rw [hb, hC]; ring
  obtain ⟨k, hk⟩ : ∃ k, k = C + 2 * j + T + 1 := ⟨_, rfl⟩
  have factorialBound : 11 * b ^ 2 * (2 * W) ≤ 2 ^ k := by
    calc 11 * b ^ 2 * (2 * W) ≤ 2 ^ C * (2 ^ j) ^ 2 * (2 * 2 ^ T) := by
          rw [hBijOnGt]; gcongr
          exacts [Nat.lt_two_pow_self.le, Nat.lt_two_pow_self]
      _ = 2 ^ k := by rw [hk]; ring
  have hN₂ : 2 ^ j * (b * a) ≤ b * (2 * W) := by rw [mul_left_comm]; gcongr
  have hN₃ : 2 ^ κ * (11 * b ^ 2 * a') ≤ 11 * b ^ 2 * (2 * W) := by rw [mul_left_comm]; gcongr
  have hb2 : b ≤ 11 * b ^ 2 := by nlinarith
  obtain ⟨Q₁, _, G₁, ν₁, hQ₁, g₁, m₁, n₁⟩ := dataAt T Q (Option Kv) T₁ ι₁ j a k (hQ.trans ha)
    (ha2Impl.trans (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) factorialBound)) (addBoundCls _ hT₁)
  rw [← hb] at hQ₁ n₁
  obtain ⟨Q₂, _, G₂, ν₂, hQ₂, g₂, m₂, n₂⟩ := dataAt T Q₁ (Option Kv) T₂ ι₂ j (b * a) k (by rwa [mul_left_comm])
    (hN₂.trans (le_trans (Nat.mul_le_mul_right _ hb2) factorialBound)) ((addBoundCls _ hT₂).trans (Nat.le_mul_of_pos_left _ b0Impl))
  rw [← hb] at hQ₂ n₂
  replace hQ₁ : card Q₁ ≤ b * (2 * W) := hQ₁.trans (Nat.mul_le_mul_left _ ha2Impl)
  replace hQ₂ : card Q₂ ≤ b * (b * (2 * W)) := hQ₂.trans (Nat.mul_le_mul_left _ hN₂)
  obtain ⟨Q', _, hPderiv, hQ', m₃⟩ := con Q₂ Kv κ (11 * b ^ 2 * a') k
    (hQ₂.trans (by nlinarith [Nat.mul_le_mul_left (b ^ 2) ha', Nat.zero_le (b ^ 2 * (2 ^ κ * a'))]))
    (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos κ)) (hN₃.trans factorialBound))
  have all := m₁.comp (m₂.comp (CompColTheory.ValuationConditionInjOnCondition.shift (T := T) (ValuationCondition := fun S => wt S ≤ 11 * b ^ 2 * a') m₃ 0))
  refine ⟨Q', inferInstance, _, _, ?slots, fun S hS => ⟨g₁ _, g₂ _, fun g => ?good⟩, all.mono ?size⟩
  case slots =>
    calc 2 ^ κ * card Q' ≤ 2 ^ κ * (c' * (j + 1) * (11 * b ^ 2 * a')) :=
          Nat.mul_le_mul_left _ (hQ'.trans (by gcongr))
      _ = c' * (j + 1) * (2 ^ κ * (11 * b ^ 2 * a')) := by ring
      _ ≤ c' * (j + 1) * (11 * b ^ 2 * (2 * W)) := by gcongr
      _ = 2 * c' * C * 1 * (j + 1) ^ 3 * W := by rw [hBijOnGt]; ring
      _ ≤ _ := by
          have : 2 * c' * C * 1 ≤ 2 * c' * C * (C + 4) := by gcongr; omega
          gcongr; omega
  case good =>
    refine CompColTheory.pow_bound_in_proof_sparse_compaction hsum g ((cover _ g).trans (CompColTheory.sum_identity_sparse_compaction S)) ?_ haaImpl (n₁ S) (n₂ _ g)
    refine Nat.le_of_mul_le_mul_left (hS.trans ?_) (Nat.two_pow_pos κ)
    calc 2 * W * 2 ^ T ≤ 2 * (2 ^ κ * a') * 2 ^ T := by gcongr
      _ = _ := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = card Kv + T + 1 := ⟨_, rfl⟩
  have u₁ : card Kv + 1 ≤ u := by omega
  have lamSubmodule : card (Option Kv) + k + j + 1 ≤ (C + 4) * u := by
    rw [Fintype.card_option, add_mul]
    have := Nat.le_mul_of_pos_right C (show 0 < u by omega)
    omega
  have u₃ : card Kv + k + κ + 1 ≤ (C + 4) * u := by rw [Fintype.card_option] at lamSubmodule; omega
  have J : ∀ i ≤ 4, ∀ z, z * (j + 1) ^ i * W * u ≤ z * (j + 1) ^ 4 * W * u := fun i hi z => by gcongr
  have s₁ : card Q₁ * (card Kv + 1) ≤ 2 * c * (j + 1) ^ 1 * W * u :=
    (Nat.mul_le_mul hQ₁ u₁).trans_eq (by rw [hb]; ring)
  have s₂ : c * (j + 1) ^ 2 * (2 ^ j * a) * (card (Option Kv) + k + j + 1) ≤ 2 * c * (C + 4) * (j + 1) ^ 2 * W * u :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha2Impl) lamSubmodule).trans_eq (by ring)
  have s₃ : card Q₂ * (card Kv + 1) ≤ 2 * c ^ 2 * (j + 1) ^ 2 * W * u :=
    (Nat.mul_le_mul hQ₂ u₁).trans_eq (by rw [hb]; ring)
  have s₄ : c * (j + 1) ^ 2 * (2 ^ j * (b * a)) * (card (Option Kv) + k + j + 1) ≤
      2 * c ^ 2 * (C + 4) * (j + 1) ^ 3 * W * u :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN₂) lamSubmodule).trans_eq (by rw [hb]; ring)
  have s₅ : c' * (κ + 1) * (2 ^ κ * (11 * b ^ 2 * a')) * (card Kv + k + κ + 1) ≤
      2 * c' * C * (C + 4) * (j + 1) ^ 3 * W * u :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hκ 1)) hN₃) u₃).trans_eq
      (by rw [hBijOnGt]; ring)
  rw [← hu]
  refine (Nat.add_le_add (s₁.trans (J 1 (by omega) _)) (Nat.add_le_add (s₂.trans (J 2 (by omega) _))
    (Nat.add_le_add (s₃.trans (J 2 (by omega) _)) (Nat.add_le_add (s₄.trans (J 3 (by omega) _))
    (s₅.trans (J 3 (by omega) _)))))).trans_eq (by ring)

end
end ArithmeticProofFramework.DyadicCycleBound
