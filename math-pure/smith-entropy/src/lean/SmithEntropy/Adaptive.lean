module

public import SmithEntropy.Peel

@[expose] public section
noncomputable section

/-! The upper bound charges a positive reply to a disappearing prime, which need not be the one just queried. -/

namespace SmithEntropy.Layers

open Function Finset
variable {B r : ℕ} {x y : Profile}

theorem strict_step {a : ℕ} (p : Prime) (hp : p ∈ pool B a) (d : ℕ) :
    pool (B / p.val ^ d) (advance a p d) ⊂ pool B a := by
  obtain ⟨pb,ap⟩ := (in_pool p).mp hp
  have ha : a ≤ advance a p d := by unfold advance;split <;> omega
  have sub : pool (B / p.val ^ d) (advance a p d) ⊆ pool B a := by
    intro q h
    rw [in_pool] at h ⊢
    exact ⟨h.1.trans (Nat.div_le_self _ _), ha.trans h.2⟩
  refine ⟨sub,?_⟩
  intro back
  have p' := (in_pool p).mp (back hp)
  by_cases e : d = 0
  · have := p'.2; simp [advance,e] at this
  have two : 2 ≤ p.val ^ d := by
    have u := p.property.two_le
    exact u.trans ((pow_one p.val).symm.le.trans
      (Nat.pow_le_pow_right p.property.pos (Nat.pos_of_ne_zero e)))
  have half : B / p.val ^ d ≤ B/2 := Nat.div_le_div_left two (by decide)
  have pp := p'.1.trans half
  obtain ⟨m,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (B/2)
    (by have := p.property.two_le;omega)
  let l : Prime := ⟨m,prime⟩
  have hl : l ∈ pool B a := (in_pool _).mpr ⟨by change m ≤ B;omega,
    ap.trans (pp.trans lo.le)⟩
  exact lo.not_ge (((in_pool _).mp (back hl)).1.trans half)

theorem bounded_search (n : ℕ) (r B a : ℕ) (small : (pool B a).card ≤ n) :
    ∃ t : Tree n, ∀ x, Valid B r x → From a x → t.run x = x := by
  induction n generalizing B a with
  | zero =>
    refine ⟨.returnProfile 0,fun x h f => ?_⟩
    change (0 : Profile) = x
    ext1 q
    by_contra ne
    have hq := h.in_pool_of_pos f (q:=q) (Nat.pos_of_ne_zero (Ne.symm ne))
    exact (card_pos.mpr ⟨_,hq⟩).not_ge small
  | succ n ih =>
    by_cases live : (pool B a).Nonempty
    · let p := (pool B a).min' live
      have hp : p ∈ pool B a := min'_mem _ live
      have lo : ∀ q ∈ pool B a, p ≤ q := fun _ h => min'_le _ _ h
      have bound (d : ℕ) :
          (pool (B / p.val^d) (advance a p d)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card (strict_step p hp d)) small)
      choose c good using fun d => ih _ _ (bound d)
      refine ⟨.ask (p,0) (fun d => Tree.translate (shift p) (put p d) (c d)),?_⟩
      intro x h f
      rw [Tree.run,Tree.translation,good _ _ (affordable h p) (lower_after h f p lo),restore]
    · refine ⟨.returnProfile 0,fun x h f => ?_⟩
      change (0 : Profile) = x
      ext1 q
      by_contra ne
      exact live ⟨_,h.in_pool_of_pos f (q:=q) (Nat.pos_of_ne_zero (Ne.symm ne))⟩

theorem adaptive_optimum (B : ℕ) (hr : 0 < r) :
    IsLeast {n | ∃ t : Tree n, t.recovers B r} (Nat.primeCounting B) := by
  have k : (pool B 0).card ≤ Nat.primeCounting B := by simp [pool,primes_size]
  obtain ⟨t,e⟩ := bounded_search _ r _ _ k
  refine ⟨⟨t, fun x h => e _ h (by simp [From])⟩,?_⟩
  rintro _ ⟨u,h⟩
  exact Tree.lower h hr
end SmithEntropy.Layers
