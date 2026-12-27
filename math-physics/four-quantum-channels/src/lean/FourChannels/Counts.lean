module

public import FourChannels.Thresholds

@[expose] public section
noncomputable section

namespace FourChannels
open Set

variable {D : Type} [Fintype D] [DecidableEq D] [Nontrivial D]

theorem four_count : {T : Table D | Listed T}.ncard = 4 := by
  have e : {T : Table D | Listed T} = Set.range (standard D) := by
    ext T
    simp [Listed,eq_comm]
  rw [e,Set.ncard_range_of_injective four_distinct,Nat.card_eq_fintype_card,kind_count]

theorem insert_count {X : Type} {P : X → Prop} {m : ℕ} {v : X}
    (hc : {x | P x}.ncard = m) (hm : m ≠ 0) (hv : ¬ P v) :
    {x | P x ∨ x = v}.ncard = m+1 := by
  have e : {x | P x ∨ x = v} = insert v {x | P x} := by ext; simp [or_comm]
  rw [e,ncard_insert_of_notMem hv (finite_of_ncard_ne_zero (hc ▸ hm)),hc]

theorem five_count : {T : Table D | Five T}.ncard = 5 :=
  insert_count four_count (by decide) positivity_boundary.2.2.2.2

theorem seven_count : {T : Table D | Seven T}.ncard = 7 := by
  obtain ⟨z,w,hn⟩ := exists_pair_ne D
  have e := wings_forbidden hn
  have hr : ¬ Five (copyRow D) := fun h => e.1 (h.positive.at_one z)
  have hc : ¬ (Five (copyCol D) ∨ copyCol D = copyRow D) :=
    fun h => h.elim (fun v => e.2.1 (v.positive.at_one z)) (Ne.symm e.2.2)
  simp only [Seven,← or_assoc]
  exact insert_count (insert_count five_count (by decide) hr) (by decide) hc

theorem coin_outside : ¬ Seven coin := by
  intro h
  exact coin_not_listed ((cyclic_iff_four (le_refl 2) coin_channel).mp
    (h.passes.2 _ (by decide) _))

theorem binary_counts :
    {T : Table Bit | TP T ∧ TwoBitTest T}.ncard = 8 ∧
    {T : Table Bit | TP T ∧ TwoBitTest T ∧ AtOne T 0}.ncard = 6 ∧
    {T : Table Bit | TP T ∧ TwoBitTest T ∧ Positive T}.ncard = 6 ∧
    {T : Table Bit | Channel T ∧ TwoBitTest T}.ncard = 5 := by
  have hc : ¬ Five coin := fun h => coin_outside (.inl h)
  have v := insert_count five_count (by decide) hc
  simp only [eight_iff,(six_iff 0).1,(six_iff 0).2,binary_square_iff]
  exact ⟨insert_count seven_count (by decide) coin_outside,v,v,
    insert_count four_count (by decide) coin_not_listed⟩

theorem successor_counts {d : ℕ} [NeZero d] (hd : 2 ≤ d) (z : Fin d) :
    {T : Table (Fin d) | TP T ∧ Passes T}.ncard = 7 ∧
    {T : Table (Fin d) | TP T ∧ Passes T ∧ AtOne T z}.ncard = 5 ∧
    {T : Table (Fin d) | TP T ∧ Passes T ∧ Positive T}.ncard = 5 ∧
    {T : Table (Fin d) | Channel T ∧ Passes T}.ncard = 4 := by
  let : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact hd)
  have e (T : Table (Fin d)) : Channel T ∧ Passes T ↔ Listed T := by
    constructor
    · exact fun ⟨h,p⟩ => (cyclic_iff_four hd h).mp p
    · rintro ⟨k,rfl⟩
      exact ⟨standard_channel k,Listed.universal ⟨k,rfl⟩ _ (by unfold depth; split <;> decide) _⟩
  simp only [seven_iff hd,(five_iff hd z).1,(five_iff hd z).2,e]
  exact ⟨seven_count,five_count,five_count,four_count⟩

end FourChannels
