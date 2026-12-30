import SplitArithmetic.Local

/-! No primality hypothesis on the level. -/
namespace SplitArithmetic

def admissibleLevel (n : ℕ) :=
  ¬4 ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → p % 4 = 1

theorem admissible_down {m n : ℕ} (h : m ∣ n) (g : admissibleLevel n) :
    admissibleLevel m :=
  ⟨fun e => g.1 (e.trans h), fun p hp a b => g.2 p hp (a.trans h) b⟩

theorem necessary (m : ℕ) (g : root m 1) : admissibleLevel m := by
  refine ⟨fun d => fails_four (roots_down d g), ?_⟩
  intro p hp e a
  let : Fact p.Prime := ⟨hp⟩
  have u := (root_field (p:=p)).mp (roots_down e g)
  have b := hp.eq_two_or_odd.resolve_left a
  omega

theorem sufficient (m : ℕ) : admissibleLevel m → root m 1 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact fun h => False.elim (h.1 (dvd_zero _))
  | prime_pow p n hp =>
    intro h
    by_cases a : n = 0
    · subst n
      exact ⟨0,by simp⟩
    by_cases b : p = 2
    · subst p
      have g : n < 2 := by
        by_contra! e
        exact h.1 (Nat.pow_dvd_pow 2 e)
      rw [show n = 1 by omega, pow_one]
      exact ⟨1,by decide⟩
    have d := h.2 p hp (dvd_pow_self p a) b
    exact prime_tower hp b (by omega) n
  | coprime a b _ _ c g h =>
    intro f
    exact (join_roots c).mpr ⟨g (admissible_down (dvd_mul_right _ _) f),
      h (admissible_down (dvd_mul_left _ _) f)⟩

theorem quarter_turn (m : ℕ) :
    (∃ T, permitted m T ∧ compose T T = scalar (-1)) ↔ admissibleLevel m := by
  rw [square_test (d:=1) one_pos]
  exact ⟨necessary _,sufficient _⟩

theorem negation_fails (a : ℤ) : ¬(3:ℤ) ∣ a^2+1 := by
  intro e
  have n := necessary 3 ⟨a,e⟩
  exact (by decide : (3:ℕ) % 4 ≠ 1) (n.2 3 (by decide) (dvd_refl _) (by decide))

theorem first_controls :
    (∀ d : ℤ, 0 < d → ((∃ T, permitted 1 T ∧ compose T T = scalar (-d)) ↔
        ∃ T, permitted 2 T ∧ compose T T = scalar (-d))) ∧
    occurs 1 3 ∧ ¬ occurs 2 3 := by
  refine ⟨?_, (discriminant_test _ _).mpr ⟨1,by decide⟩, ?_⟩
  · intro d hd
    rw [square_test hd,square_test hd]
    constructor
    · intro _
      have h := parity_square d
      exact ⟨d,by omega⟩
    exact fun _ => ⟨0,one_dvd _⟩
  intro h
  have e := (discriminant_at_trace 2 1 1).mp (by exact h)
  obtain ⟨T,p,g,_⟩ := e
  obtain ⟨x,lo,hi,dx⟩ := (scan (by decide : (0:ℤ) < 2) 1 1).mp ⟨T,p,g⟩
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> exact absurd dx (by decide)

theorem five_change :
    permitted 5 (chosen 0 1 2) ∧ compose (chosen 0 1 2) (chosen 0 1 2) = scalar (-1) ∧
    seed 0 1 2 = (-4,-5) ∧ act (chosen 0 1 2) up = west - (2:ℤ) • up := by
  unfold permitted
  decide

end SplitArithmetic
