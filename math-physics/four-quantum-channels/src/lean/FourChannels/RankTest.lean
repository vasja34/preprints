module

public import FourChannels.Features

@[expose] public section
noncomputable section

namespace FourChannels.Marked
open Kind

variable {r k : ℕ}

theorem enough_words (r : ℕ) : 3 ≤ Fintype.card (Words r (depth (r+2))) := by
  simp only [Words,Word,Fintype.card_fun,Fintype.card_fin]
  unfold depth
  split
  · exact le_trans (by decide : 3 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _)
  · exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left (by omega) _)

theorem zero_impossible {U : Table (Words r k)} (h : 3 ≤ Fintype.card (Words r k))
    (ht : TP U) (ℓ : Nat.Primes) (s : Finset Pair) : ¬ factors ℓ 0 s U := by
  intro f
  obtain ⟨u,v,e⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by decide : 1 < 3) h)
  have eq (w : Words r k) : U ⟨w,w,u,u⟩ = U ⟨w,w,u,v⟩ := by
    apply f
    intro p _
    cases p <;> simp [feature,zero_probe h]
  have ht' := ht u u
  simp only [eq,ht u v,ite_eq_right e,ite_true,eq_self,zero_ne_one] at ht'

/-- The numerical criterion uses one prime, one threshold and the
canonical arithmetic witness in `reading`. -/
theorem rank_classification {T : Table (Fin (r+2))} (h : Channel T)
    (ℓ : Nat.Primes) {t : ℝ} (ht : 0 < t) :
    let U := power T (depth (r+2))
    Transport (chartShift r) (global (chartShift r)) ∧
    (Covariant U (induced (shiftOnSamples r)) ↔ factors ℓ t Finset.univ U) ∧
    (factors ℓ t Finset.univ U ↔ factors ℓ t four U) ∧
    (factors ℓ t four U ↔ Respects T) ∧
    (Respects T ↔ Listed T) := by
  intro U
  have hd : 2 ≤ r+2 := by omega
  have e := marked_classification h
  have one : Covariant U (induced (shiftOnSamples r)) ↔ factors ℓ t Finset.univ U := by
    rw [six_iff_invariant (enough_words r) ℓ ht,← invariant_zero]
    change _ ↔ AllPatterns T 0
    have q : induced (shiftOnSamples r) = tick (r+2) := (actionIso r _).left_inv _
    rw [q]
    exact tick_patterns hd
  have six : factors ℓ t Finset.univ U → factors ℓ t four U := by
    intro a
    obtain ⟨k,hk⟩ := e.2.2.mp (e.2.1.mp (one.mpr a))
    unfold U
    rw [hk,standard_power]
    exact four_enough (enough_words r) ℓ ht k
  have m : factors ℓ t Finset.univ U ↔ factors ℓ t four U :=
    ⟨six,fun f => f.mono (Finset.subset_univ _)⟩
  exact ⟨e.1,one,m,(one.trans m).symm.trans e.2.1,e.2.2⟩

end FourChannels.Marked
