-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J submoduleSubmonoidEnd Kg : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kg]

def zModNodeConvexHull {L : Type} (c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) (y : J × L → F) (p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg ⊕ L)) : F :=
  p.2.elim (fun k => c (p.1, .inl k)) (Sum.elim (fun g => c (p.1, .inr g)) fun t => y (p.1, t))

lemma inl_strict_bound {σ : ℕ} (hJImpl : card J ≤ 2 ^ σ) (η : ℕ) : ∃ col : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Fin η → F,
    SubmoduleCard (η * (10 ^ 8 * card J * (card submoduleSubmonoidEnd + card Kg + η + σ + 1) ^ 3)) col ∧ ∀ c, RangeRenaming (fun j k => c (j, .inl k)) →
      (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
      ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
        2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
          ∀ t, col c (j, t) = m t} <
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η := by
  induction η with
  | zero => exact ⟨0, submodule_in_proof_const one_gt fun x => by simp [funext_iff], fun c _ => ⟨by simp, by simp⟩⟩
  | succ η ih =>
    obtain ⟨col, inlGt, hcol⟩ := ih
    obtain ⟨bit, hBitInlBound, primeBitCol⟩ := inl_bound (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kg := Kg ⊕ Fin η) hJImpl
    refine ⟨fun c p => Fin.cons (α := fun _ => F) (bit (zModNodeConvexHull c (col c)) p.1) (fun t => col c (p.1, t)) p.2, ?_,
      fun c hc => ?_⟩
    · refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_gt_host (submodule_gt_ring inlGt (Sum.map id fun p => (p.1, p.2.succ))) (submodule_gt_ring hBitInlBound (Sum.elim
        (fun p => p.2.elim (fun k => .inl (p.1, .inl k)) (Sum.elim (fun g => .inl (p.1, .inr g))
          fun t => .inr (p.1, t.succ))) fun j => .inr (j, 0)))) ?_) fun x => propext_exacts_eq ?_
      · rw [add_mul η 1, one_mul, Fintype.card_sum, Fintype.card_fin]
        exact Nat.add_le_add (by gcongr; omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
      have e : (fun p : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg ⊕ Fin η) => x (p.2.elim (fun k => .inl (p.1, .inl k))
          (Sum.elim (fun g => .inl (p.1, .inr g)) fun t => .inr (p.1, t.succ)))) =
          zModNodeConvexHull (fun i => x (.inl i)) fun p => x (.inr (p.1, p.2.succ)) := by
        ext ⟨j, k | g | t⟩ <;> rfl
      simp only [Sum.map_inl, Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, e]
      refine Iff.trans ?_ (and_congr_right fun h => by rw [h])
      simp only [funext_iff, Prod.forall, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, forall_and, and_comm]
    obtain ⟨c1, c2⟩ := hcol c hc
    obtain ⟨b1_impl, b2_impl⟩ := primeBitCol (zModNodeConvexHull c (col c)) hc
    refine ⟨fun i j h => Fin.forall_fin_succ.2 ⟨b1_impl i j h, c1 i j h⟩, fun γ m ρ => ?_⟩
    have a := c2 γ (fun t => m t.succ) ρ
    have b := b2_impl (Sum.elim γ fun t => m t.succ) ρ (m 0)
    simp only [zModNodeConvexHull, Sum.forall, Sum.elim_inl, Sum.elim_inr, and_assoc, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, and_comm (a := bit _ _ = m 0)] at a b ⊢
    have := Nat.mul_le_mul_left (2 ^ η) b
    rw [pow_succ, mul_assoc]
    rw [mul_add] at this
    omega

lemma pow_bound_in_proof_bit_col {n k σ η : ℕ} (hη : η ≤ σ) :
    η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ 10 ^ 12 * n * (k + σ + 1) ^ 5 := by
  obtain ⟨β, hβ⟩ : ∃ β, β = k + σ + 1 := ⟨_, rfl⟩
  have a : η * (10 ^ 8 * n * (k + η + σ + 1) ^ 3) ≤ β * (10 ^ 8 * n * (2 * β) ^ 3) := by gcongr <;> omega
  have b : n * β ^ 4 ≤ n * β ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  rw [← hβ]
  nlinarith [Nat.zero_le (n * β ^ 5)]

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
