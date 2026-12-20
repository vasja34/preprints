module

public import AbsoluteShtuka.Realization.OmegaPrime

@[expose] public section

/- The additive part of the homotopy-fibre obstruction.
   SH and its continuity and localization theorems are not postulated here.
   The exactness and finite-support hypotheses are explicit parameters. -/
noncomputable section
namespace AbsoluteShtuka.Realization.Gluing
open Function
abbrev Place := Nat.Primes
abbrev Labels := Place → ℤ
def finite (u : Labels) := {p | u p ≠ 0}.Finite
def slot (i k : ℕ) : Place := Infinite.natEmbedding Place (Nat.pair i k)

theorem apart {i k j l} (e : slot i k = slot j l) : i = j ∧ k = l :=
  Nat.pair_eq_pair.mp ((Infinite.natEmbedding Place).injective e)

open Classical in
def mask (x : ℕ → Bool) : Labels := fun p => if ∃ i k, slot i k = p ∧ x i = true then 1 else 0

theorem on_slot (x : ℕ → Bool) (i k : ℕ) : mask x (slot i k) = if x i then 1 else 0 := by
  unfold mask
  split
  · next h =>
    obtain ⟨j,l,e,m⟩ := h
    rw [← (apart e).1,m]
    rfl
  · next h =>
    have b : x i ≠ true := fun t => h ⟨i,k,rfl,t⟩
    simp [b]

theorem infinite_difference {x y : ℕ → Bool} (h : finite (mask x - mask y)) : x = y := by
  funext i
  by_contra d
  have sub : Set.range (slot i) ⊆ {p | (mask x - mask y) p ≠ 0} := by
    rintro _ ⟨k,rfl⟩
    simp only [Set.mem_ofPred_eq,Pi.sub_apply,on_slot]
    cases u : x i <;> cases v : y i <;> simp_all
  exact (Set.infinite_range_of_injective (f:=slot i) (fun _ _ e => (apart e).2)) (h.subset sub)

variable {S P H : Type*} [AddCommGroup S] [AddCommGroup P] [AddCommGroup H]

/-- f compares the sum to the product on π₁. δ is the connecting map.
    The probe reads one fixed compact summand at all places. -/
structure Test (f : S →+ P) (δ : P →+ H) where
  write : Labels →+ P
  read : P →+ Labels
  split : ∀ x, read (write x) = x
  compact : ∀ a, finite (read (f a))
  supported : ∀ x, finite x → ∃ a, f a = write x
  exactness : ∀ b, δ b = 0 ↔ ∃ a, f a = b

variable {f : S →+ P} {δ : P →+ H} (t : Test f δ)
theorem zero_iff (x : Labels) : δ (t.write x) = 0 ↔ finite x := by
  rw [t.exactness]
  constructor
  · rintro ⟨a,h⟩
    have m := t.compact a
    rw [h,t.split] at m
    exact m
  · exact t.supported x

theorem same (x y : Labels) : δ (t.write x) = δ (t.write y) ↔ finite (x-y) := by
  rw [← zero_iff t,map_sub,map_sub,sub_eq_zero]

theorem continuum (origin : H) :
    Injective (fun x : ℕ → Bool => origin + δ (t.write (mask x))) :=
  fun _ _ e => infinite_difference ((same t _ _).mp (add_left_cancel e))

#print axioms infinite_difference
#print axioms zero_iff
#print axioms same
#print axioms continuum
end AbsoluteShtuka.Realization.Gluing
