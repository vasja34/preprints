module

public import Init

/-!
# Classification of cyclic orders by Boolean return profiles

Under restricted clock support `Supported D t := ∃ k, t ∣ D^k`, two cyclic orders
produce identical Boolean return profiles if and only if they are equal or neither is
`D`-supported. Any postprocessor consuming only return profiles is blind to all unsupported orders.
-/

@[expose] public section

namespace ShorterNotFaster

/-- An order `a` is `D`-supported when it divides some power `D^k`. -/
def Supported (D a : Nat) : Prop := ∃ k : Nat, a ∣ D ^ k

abbrev Tick (D : Nat) := {t : Nat // Supported D t}

/-- Boolean return profile of cyclic order `a` on all `D`-supported ticks. -/
def returnProfile (D a : Nat) (t : Tick D) : Bool := decide (a ∣ t.val)

theorem tick_pos {D : Nat} (hd : 0 < D) (u : Tick D) : 0 < u.val := by
  obtain ⟨_, h⟩ := u.property
  exact Nat.pos_of_dvd_of_pos h (Nat.pow_pos hd)

theorem supported_downward {D a t : Nat} (ht : Supported D t) (h : a ∣ t) : Supported D a := by
  obtain ⟨k, hk⟩ := ht
  exact ⟨k, Nat.dvd_trans h hk⟩

theorem self_return {D a : Nat} (ha : Supported D a) :
    returnProfile D a ⟨a, ha⟩ = true :=
  decide_eq_true (Nat.dvd_refl a)

theorem profile_hits {D a : Nat} :
    (∃ u : Tick D, returnProfile D a u = true) ↔ Supported D a := by
  constructor
  · rintro ⟨u, hu⟩
    exact supported_downward u.property (of_decide_eq_true hu)
  · intro ha
    exact ⟨⟨a, ha⟩, self_return ha⟩

theorem profile_dark {D a : Nat} (ha : ¬ Supported D a) (u : Tick D) :
    returnProfile D a u = false :=
  decide_eq_false (fun h => ha (supported_downward u.property h))

theorem equal_if_visible {D a b : Nat} (eq : returnProfile D a = returnProfile D b)
    (ha : Supported D a) : a = b := by
  have hba : b ∣ a := of_decide_eq_true (show returnProfile D b ⟨a, ha⟩ = true by
    rw [← eq]; exact self_return ha)
  have hb := supported_downward ha hba
  have hab : a ∣ b := of_decide_eq_true (show returnProfile D a ⟨b, hb⟩ = true by
    rw [eq]; exact self_return hb)
  exact Nat.dvd_antisymm hab hba

theorem profile_classification {D a b : Nat} :
    returnProfile D a = returnProfile D b ↔ a = b ∨ (¬ Supported D a ∧ ¬ Supported D b) := by
  constructor
  · intro eq
    by_cases he : a = b
    · exact Or.inl he
    · exact Or.inr ⟨fun ha => he (equal_if_visible eq ha),
        fun hb => he (equal_if_visible eq.symm hb).symm⟩
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · funext u
      rw [profile_dark ha u, profile_dark hb u]

theorem first_witness {D a b : Nat} (ha : Supported D a) (hba : ¬ b ∣ a) :
    returnProfile D a ⟨a, ha⟩ ≠ returnProfile D b ⟨a, ha⟩ := by
  have hf : returnProfile D b ⟨a, ha⟩ = false := decide_eq_false hba
  rw [self_return ha, hf]
  decide

theorem witness_left {D a b : Nat} (ha : Supported D a) (h : a ≠ b) :
    ∃ u : Tick D, (u.val = a ∨ u.val = b) ∧ returnProfile D a u ≠ returnProfile D b u := by
  by_cases hba : b ∣ a
  · have hb := supported_downward ha hba
    have hab : ¬ a ∣ b := fun he => h (Nat.dvd_antisymm he hba)
    exact ⟨⟨b, hb⟩, Or.inr rfl, Ne.symm (first_witness hb hab)⟩
  · exact ⟨⟨a, ha⟩, Or.inl rfl, first_witness ha hba⟩

theorem profile_witness {D a b : Nat} (h : a ≠ b) (visible : Supported D a ∨ Supported D b) :
    ∃ u : Tick D, (u.val = a ∨ u.val = b) ∧ returnProfile D a u ≠ returnProfile D b u := by
  rcases visible with ha | hb
  · exact witness_left ha h
  · obtain ⟨u, hu, hd⟩ := witness_left hb (Ne.symm h)
    exact ⟨u, hu.symm, Ne.symm hd⟩

theorem profile_separation {D a b : Nat} :
    (∃ u : Tick D, returnProfile D a u ≠ returnProfile D b u) ↔
    a ≠ b ∧ (Supported D a ∨ Supported D b) := by
  constructor
  · rintro ⟨u, h⟩
    refine ⟨fun e => h (congrArg (fun j => returnProfile D j u) e), ?_⟩
    by_cases ha : a ∣ u.val
    · exact Or.inl (supported_downward u.property ha)
    · by_cases hb : b ∣ u.val
      · exact Or.inr (supported_downward u.property hb)
      · exact False.elim (h ((decide_eq_false ha).trans (decide_eq_false hb).symm))
  · rintro ⟨hne, vis⟩
    obtain ⟨u, _, h⟩ := profile_witness hne vis
    exact ⟨u, h⟩

/-- Coordinatewise joint return profile across an arbitrary family of clocks `C`. -/
def jointProfile {I : Type} (C X : I → Nat) (i : I) := returnProfile (C i) (X i)

theorem joint_classification {I : Type} {C X Y : I → Nat} :
    jointProfile C X = jointProfile C Y ↔
    ∀ i, X i = Y i ∨ (¬ Supported (C i) (X i) ∧ ¬ Supported (C i) (Y i)) := by
  constructor
  · intro h i
    exact profile_classification.mp (congrFun h i)
  · intro h
    funext i
    exact profile_classification.mpr (h i)

theorem postprocessor_blind {D a b : Nat} {Out : Type}
    (post : (Tick D → Bool) → Out)
    (ha : ¬ Supported D a) (hb : ¬ Supported D b) :
    post (returnProfile D a) = post (returnProfile D b) := by
  rw [profile_classification.mpr (Or.inr ⟨ha, hb⟩)]

end ShorterNotFaster
