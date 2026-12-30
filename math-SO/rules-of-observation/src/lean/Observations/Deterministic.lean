import Observations.Branching

/-! Exact criterion for equality of positive repetition maps on a finite
one-rule table. No connectivity and no cancellation are assumed. -/
namespace Observations.Tables
variable {α : Type} [DecidableEq α] {T : Book α} {v : α} {a b d : Nat}

theorem periodic_letter (p : Kills T d) (hd : 0 < d) (v : α) :
    Eqw (Decl T) (copies [v] 1) (copies [v] (1+d)) := by
  have bounded (n) (s : List α) (g : s.length ≤ n) (u : α)
      (all : ∀ x, Down T u x → x ∈ s) :
      Eqw (Decl T) (copies [u] 1) (copies [u] (1+d)) := by
    induction n generalizing s u with
    | zero =>
      have e := all u (.root _)
      rw [List.eq_nil_of_length_eq_zero (by omega : s.length = 0)] at e
      cases e
    | succ n ih =>
      by_cases h : Returns T u
      · obtain ⟨z,sz,e⟩ := buffer p hd u
        exact absorb (cover_list (branches p hd h) sz) e
      have m := all u (.root _)
      have q : (s.erase u).length ≤ n := by rw [List.length_erase_of_mem m]; omega
      have ex : Eqw (Decl T) [u] (T.children u) := .rule rfl
      refine (copies_preserve ex 1).chain (Eqw.chain (on_letters ?_)
        (copies_preserve ex (1+d)).back)
      intro x b
      refine ih _ q x ?_
      intro y c
      have ne : y ≠ u := by rintro rfl; exact h ⟨x,b,c⟩
      exact (List.mem_erase_of_ne ne).mpr (all _ (.go b c))
  exact bounded _ T.nodes (Nat.le_refl _) v (fun x _ => T.all x)

theorem all_from_first (p : Kills T d) (ha : 0 < a) :
    SameMaps (Decl T) a (a+d) := by
  by_cases l : 0 < d
  · apply reduce_to_letters.mpr
    intro x
    have g := advance (periodic_letter p l x) (a-1)
    rwa [show 1+(a-1)=a by omega,show 1+d+(a-1)=a+d by omega] at g
  rw [show a+d=a by omega]
  exact fun _ _ => same _

theorem deterministic (T : Book α) (ha : 0 < a) (d : Nat) :
    SameMaps (Decl T) a (a+d) ↔ Kills T d :=
  ⟨necessary,fun p => all_from_first p ha⟩

theorem singular_iff (T : Book α) :
    (∀ a d : Nat, 0 < a → 0 < d → ¬SameMaps (Decl T) a (a+d)) ↔ ¬Nonsingular T := by
  constructor
  · rintro h ⟨d,l,p⟩
    exact h 1 d (by decide) l (all_from_first p (by decide))
  exact fun h a d _ p b => h ⟨d,p,necessary b⟩

theorem least_period (T : Book α) (n : Nat) :
    (0 < n ∧ Kills T n ∧ ∀ r, 0 < r → Kills T r → n ≤ r) ↔
    (0 < n ∧ (∀ a, 0 < a → SameMaps (Decl T) a (a+n)) ∧
      ∀ a r, 0 < a → 0 < r → SameMaps (Decl T) a (a+r) → n ≤ r) := by
  constructor
  · rintro ⟨l,p,b⟩
    exact ⟨l,fun _ g => all_from_first p g,fun _ r _ g e => b r g (necessary e)⟩
  rintro ⟨l,p,b⟩
  exact ⟨l,necessary (p 1 (by decide)),
    fun r g e => b 1 r (by decide) g (all_from_first e (by decide))⟩

end Observations.Tables
