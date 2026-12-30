import SplitArithmetic.Separation

/-! A bounded separating query for two given positive levels. -/
namespace SplitArithmetic

theorem missing {m n : ℕ} (a : 0 < m) (g : ¬ m ∣ n) :
    ∃ p j : ℕ, p.Prime ∧ p^j ∣ m ∧ ¬p^j ∣ n := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p j hp => exact ⟨p,j,hp,dvd_refl _,g⟩
  | coprime u v hu hv c l r =>
    by_cases h : u ∣ n
    · obtain ⟨p,j,hp,b,x⟩ := r (by omega)
        (fun e => g (c.mul_dvd_of_dvd_of_dvd h e))
      exact ⟨p,j,hp,dvd_mul_of_dvd_right b u,x⟩
    obtain ⟨p,j,hp,b,x⟩ := l (by omega) h
    exact ⟨p,j,hp,dvd_mul_of_dvd_left b v,x⟩

theorem distinguishes {m n : ℕ} (a : 0 < m) (b : 0 < n) (h : ¬m ∣ n) :
    ∃ D : ℤ, spectrum n D ∧ ¬spectrum m D ∧ D ≤ 4*Nat.lcm n m := by
  obtain ⟨p,j,hp,d,g⟩ := missing a h
  obtain ⟨D,t,u,w⟩ := missing_power hp j n b g
  refine ⟨D,t,fun e => w (inherited d e.2), u.trans ?_⟩
  have q : n*p ∣ n.lcm m := by
    have c := dvd_trans d (Nat.dvd_lcm_right n m)
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_left n m
    rw [hk] at c ⊢
    apply mul_dvd_mul_left
    by_contra f
    exact g (((hp.coprime_iff_not_dvd.mpr f).pow_left j).dvd_of_dvd_mul_right c)
  rw [mul_assoc]
  have r := Nat.le_of_dvd (Nat.lcm_pos b a) q
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast r) (by decide)

theorem spectrum_inclusion (n m : ℕ) :
    (∀ D, spectrum n D → spectrum m D) ↔ m ∣ n := by
  refine ⟨fun e => ?_,fun h D t => ⟨t.1,inherited h t.2⟩⟩
  by_contra g
  have b : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact g (dvd_zero _))
  rcases Nat.eq_zero_or_pos m with rfl|a
  · have u : spectrum n (4*n) := ⟨by omega, (trace_zero _ _).mpr ⟨0, by simp⟩⟩
    have h := e _ u
    exact zero_empty h.1 h.2
  obtain ⟨D,u,v,_⟩ := distinguishes a b g
  exact v (e D u)

theorem same_even_squares (d : ℤ) : root 1 d ∧ root 2 d := by
  refine ⟨⟨0,one_dvd _⟩,d,?_⟩
  have := parity_square d
  omega

theorem difference_at_three : spectrum 1 3 ∧ ¬ spectrum 2 3 := by
  simpa only [spectrum,Nat.cast_one,Nat.cast_ofNat,mul_one, show (4:ℤ)-1 = 3 by decide,
    show (0:ℤ) < 3 by decide, true_and] using two_missing (n:=1) (by decide)

end SplitArithmetic
