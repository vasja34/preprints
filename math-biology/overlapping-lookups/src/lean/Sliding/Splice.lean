import Sliding.Local

namespace Sliding
variable {A B : Type} (q : A → A → A → B) {y : ℕ → B}

/-- thm:local|Keep the left word through address i, then switch to the right word -/
def cut (x z : ℕ → A) (i t : ℕ) := if t ≤ i then x t else z t

/-- thm:local|Extend a prefix with a block agreeing on its last two replies -/
theorem join_at (s : Rect q) (i k : ℕ) (x z : ℕ → A)
    (p : Fits q y (i+2) x)
    (r : ∀ j, i ≤ j → j < i+2+k → ask q z j = y j) :
    Fits q y (i+2+k) (cut x z i) := by
  have u := p i (by omega)
  have v := p (i+1) (by omega)
  have a := r i le_rfl (by omega)
  have b := r (i+1) (by omega) (by omega)
  have e : x (i+1) = z (i+1) :=
    s.1 _ _ _ _ _ _ _ _ (u.trans a.symm) (v.trans b.symm)
  have old (t : ℕ) (h : t ≤ i+1) : cut x z i t = x t := by
    unfold cut
    split
    · rfl
    · have : t = i+1 := by omega
      exact this.symm ▸ e.symm
  have new (t : ℕ) (h : i < t) : cut x z i t = z t := by simp [cut, Nat.not_le.mpr h]
  intro j hj
  unfold ask
  by_cases less : j < i
  · rw [old j (by omega), old (j+1) (by omega), old (j+2) (by omega)]
    exact p j (by omega)
  by_cases eq : j = i
  · subst j
    rw [old i (by omega),new (i+1) (by omega),new (i+2) (by omega)]
    exact splice q s.2 u v a b
  rw [new j (by omega),new (j+1) (by omega),new (j+2) (by omega)]
  exact r j (by omega) hj

/-- thm:local|Local to global feasibility at every length of at least three replies -/
theorem triples (s : Rect q) (y : ℕ → B) (n : ℕ) :
    (∃ x, Fits q y (n+3) x) ↔ ∀ i ≤ n, Block q y i 3 := by
  constructor
  · rintro ⟨x,h⟩ i hi
    exact ⟨x,fun j _ hj => h j (by omega)⟩
  intro h
  induction n with
  | zero =>
    obtain ⟨z,r⟩ := h 0 le_rfl
    exact ⟨z,fun j hj => r j (Nat.zero_le j) hj⟩
  | succ n ih =>
    obtain ⟨x,p⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨z,r⟩ := h (n+1) le_rfl
    exact ⟨_,join_at q s (n+1) 1 x z p r⟩

/-- thm:local|With feasibility given, combine any first-pair start and last-pair tail -/
theorem independent_ends (s : Rect q) (n : ℕ) (x l r : ℕ → A)
    (p : Fits q y (n+2) x) (a : Fits q y 2 l)
    (b : ∀ j, n ≤ j → j < n+2 → ask q r j = y j) :
    ∃ z, Fits q y (n+2) z ∧ z 0 = l 0 ∧ z (n+2) = r (n+2) ∧ z (n+3) = r (n+3) ∧
      ∀ j ≤ n, z (j+1) = x (j+1) := by
  have m := join_at q s n 0 x r p b
  have d := join_at q s 0 n l (cut x r n) a (fun j _ hj => m j (by omega))
  rw [show 0+2+n = n+2 by omega] at d
  refine ⟨_,d,rfl,?_,?_,fun j hj => interior q s.1 d p j (by omega)⟩
  · simp [cut]
  · simp [cut]

end Sliding
