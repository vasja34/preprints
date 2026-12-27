module

public import FourChannels.Outer

@[expose] public section
noncomputable section

/-! Exact classification at the physical boundary. -/

namespace FourChannels

section
variable {d : ℕ} [NeZero d] {T : Table (Fin d)}

theorem seven_iff (hd : 2 ≤ d) : TP T ∧ Passes T ↔ Seven T := by
  constructor
  · rintro ⟨ht,hp⟩
    have h := (tick_patterns hd).mp hp
    rcases d with _|(_|(_|n))
    · omega
    · omega
    · have e := invariant_zero.mp (patterns_cube.mp h)
      have hn : (0 : Bit) ≠ 1 := zero_ne_one
      have f := flat_from_cube 0 (diagonal_witness ht 0) e
      exact (f.options ht hn).resolve_right (fun v => v.2 (no_four_cube f ht hn e))
    · let z : Fin (n+3) := ⟨0,by omega⟩
      let w : Fin (n+3) := ⟨1,by omega⟩
      let v : Fin (n+3) := ⟨2,by omega⟩
      have hzw : z ≠ w := by simp [z,w]
      have hzv : z ≠ v := by simp [z,v]
      have hwv : w ≠ v := by simp [w,v]
      have f := flat_from_pairs z (diagonal_witness ht z) (invariant_zero.mp (patterns_square.mp h))
      exact (f.options ht hzw).resolve_right (fun u => u.2 (no_four_square f ht hzw hzv hwv))
  · intro h
    let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hd)
    exact ⟨h.passes.1,h.passes.2 _ (by unfold depth; split <;> decide) _⟩

theorem five_iff (hd : 2 ≤ d) (z : Fin d) :
    (TP T ∧ Passes T ∧ AtOne T z ↔ Five T) ∧
    (TP T ∧ Passes T ∧ Positive T ↔ Five T) := by
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hd)
  obtain ⟨w,hw⟩ := exists_ne z
  have cut {T : Table (Fin d)} (ht : TP T) (hp : Passes T) (ha : AtOne T z) : Five T :=
    Seven.five (Ne.symm hw) ((seven_iff hd).mp ⟨ht,hp⟩) ha
  have rev {T : Table (Fin d)} (h : Five T) : TP T ∧ Passes T := (seven_iff hd).mpr (.inl h)
  exact ⟨⟨fun ⟨t,p,h⟩ => cut t p h,
        fun h => ⟨(rev h).1,(rev h).2,h.positive.at_one z⟩⟩,
    ⟨fun ⟨t,p,h⟩ => cut t p (h.at_one z),
        fun h => ⟨(rev h).1,(rev h).2,h.positive⟩⟩⟩

end

def TwoBitTest (T : Table Bit) := ∀ p, Covariant (power T 2) p

variable {S : Table Bit}

theorem eight_iff : TP S ∧ TwoBitTest S ↔ Seven S ∨ S = coin := by
  constructor
  · rintro ⟨ht,h⟩
    have e := (pattern_congr _ _ (finTwoArrowEquiv _) (power_two S) (ε := 0)).mp
      (invariant_zero.mpr (invariant_all.mp h))
    have f := flat_from_pairs 0 (diagonal_witness ht 0) (invariant_zero.mp e)
    have hn : (0 : Bit) ≠ 1 := zero_ne_one
    exact (f.options ht hn).imp_right (fun v => v.1.trans parity_coin)
  · rintro (h|rfl)
    · exact ⟨h.passes.1,h.passes.2 _ (by decide)⟩
    · exact ⟨coin_channel.trace,coin_two⟩

theorem six_iff (z : Bit) :
    (TP S ∧ TwoBitTest S ∧ AtOne S z ↔ Five S ∨ S = coin) ∧
    (TP S ∧ TwoBitTest S ∧ Positive S ↔ Five S ∨ S = coin) := by
  obtain ⟨w,hw⟩ := exists_ne z
  have cut {S : Table Bit} (ht : TP S) (hp : TwoBitTest S) (ha : AtOne S z) :
      Five S ∨ S = coin :=
    (eight_iff.mp ⟨ht,hp⟩).imp_left (fun h => Seven.five (Ne.symm hw) h ha)
  have rev {S : Table Bit} (h : Five S ∨ S = coin) : TP S ∧ TwoBitTest S ∧ Positive S := by
    have e := eight_iff.mpr (h.imp_left Or.inl)
    refine ⟨e.1,e.2,?_⟩
    rcases h with v|rfl
    · exact v.positive
    exact ((cp_iff_choi _).mpr coin_channel.positive).to_positive
  exact ⟨⟨fun ⟨t,p,h⟩ => cut t p h,
        fun h => ⟨(rev h).1,(rev h).2.1,(rev h).2.2.at_one z⟩⟩,
    ⟨fun ⟨t,p,h⟩ => cut t p (h.at_one z),rev⟩⟩

theorem binary_square_iff :
    Channel S ∧ TwoBitTest S ↔ Listed S ∨ S = coin := by
  constructor
  · rintro ⟨hc,hp⟩
    have hs := (cp_iff_choi _).mpr hc.positive
    rcases (six_iff 0).2.mp ⟨hc.trace,hp,hs.to_positive⟩ with (h|rfl)|e
    · exact .inl h
    · exact (positivity_boundary.2.2.2.1 hs).elim
    exact .inr e
  · rintro (⟨e,rfl⟩|rfl)
    · exact ⟨standard_channel _,Listed.universal ⟨e,rfl⟩ 2 (by decide)⟩
    exact ⟨coin_channel,coin_two⟩

end FourChannels
