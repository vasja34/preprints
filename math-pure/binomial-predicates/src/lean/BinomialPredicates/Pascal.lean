module
public import BinomialPredicates.Staircase
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section
namespace BinomialPredicates

theorem pascal_coef_eq (n i : ℕ) (hn : 0 < n) (hi : 0 < i) :
    n.choose i * i = n * (n - 1).choose (i - 1) := by
  simpa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hi] using
    (Nat.add_one_mul_choose_eq (n - 1) (i - 1)).symm

theorem pascal_row_unit (n i : ℕ) (hn : 0 < n) (hi : 0 < i) (hc : n.Coprime i) :
    n.choose i ≡ 0 [MOD n] := by
  apply Nat.ModEq.cancel_right_of_coprime hc
  rw [pascal_coef_eq n i hn hi, zero_mul]
  exact Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right ..)

theorem pascal_row_jump (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n.choose p ≡ n / p [MOD n] := by
  have : Fact p.Prime := ⟨hp⟩
  have ha : n.choose p = n / p * (n - 1).choose (p - 1) := by
    apply Nat.mul_right_cancel hp.pos
    rw [pascal_coef_eq _ _ hn hp.pos, Nat.mul_right_comm (n / p), Nat.div_mul_cancel hd]
  have le := Nat.le_of_dvd hn hd
  have pos := hp.pos
  have hl : p - 1 < p := by omega
  have eq : (n - 1) % p = p - 1 := by
    have he : n - 1 = (p - 1) + (n / p - 1) * p := by
      rw [Nat.sub_mul, one_mul, Nat.div_mul_cancel hd]
      omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n - 1) (k := p - 1)
  rw [eq, Nat.mod_eq_of_lt hl, Nat.div_eq_of_lt hl, Nat.choose_self,
      Nat.choose_zero_right, mul_one] at h
  have z := h.mul_left' (n / p)
  rw [Nat.div_mul_cancel hd, mul_one] at z
  rw [ha]
  exact z

def pascalRowPrefix (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => pascalRowPrefix n i + n.choose (i + 1)

theorem pascal_row_mass (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    pascalRowPrefix n k ≡ divisorMass n k [MOD n] := by
  induction k with
  | zero => exact Nat.ModEq.refl 0
  | succ k ih =>
    specialize ih (by omega)
    rw [pascalRowPrefix, divisorMass]
    split
    · rename_i h
      have co : ¬ n.Coprime (k + 1) := by
        intro c
        have e := Nat.dvd_gcd h.2 (dvd_refl _)
        rw [c.gcd_eq_one, Nat.dvd_one] at e
        omega
      exact ih.add (pascal_row_jump _ _ (by omega) (nonunit_lt_double_minfac n _ (by omega) hk co).1 h.2)
    · rename_i h
      have co : n.Coprime (k + 1) := by
        by_contra c
        have a := nonunit_lt_double_minfac n _ (by omega) hk c
        exact h ⟨a.1.two_le, a.2⟩
      simpa using ih.add (pascal_row_unit _ _ (by omega) (by omega) co)

/-- Equivalence between `C(n, k)` and `1 + ∑_{i=1}^k binom(n, i)` modulo `n` on `[0, 2 * n.minFac)`. -/
theorem pascal_row_joint (n k : ℕ) (hn : 2 ≤ n) (hk : k < 2 * n.minFac) :
    binomProbe n k ≡ 1 + pascalRowPrefix n k [MOD n] :=
  (staircase n k hn hk).trans ((pascal_row_mass n k hn hk).symm.add_left 1)

/-- Finite-difference stencil testing invisibility to fixed cyclic periods. -/
def diffStencil (w : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | [], j => w j
  | a :: l, j => diffStencil w l j - diffStencil w l (j + a)

theorem stencil_preserve (w : ℕ → ℤ) (r : ℕ) (hw : ∀ j, w j = w (j + r))
    (l : List ℕ) (j : ℕ) : diffStencil w l j = diffStencil w l (j + r) := by
  induction l generalizing j with
  | nil => exact hw j
  | cons a l ih =>
    simp only [diffStencil]
    rw [ih j, ih (j + a), show j + a + r = j + r + a by omega]

theorem stencil_invisible (w : ℕ → ℤ) (r : ℕ) (hw : ∀ j, w j = w (j + r))
    (l : List ℕ) (hr : r ∈ l) (j : ℕ) : diffStencil w l j = 0 := by
  induction l generalizing j with
  | nil => simp at hr
  | cons a l ih =>
    rw [diffStencil]
    rcases List.mem_cons.mp hr with h | h
    · subst a; exact sub_eq_zero.mpr (stencil_preserve w r hw l j)
    · rw [ih h j, ih h (j + a), sub_zero]

def unitImpulse (j : ℕ) : ℤ := if j = 1 then 1 else 0

theorem stencil_separate (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (j : ℕ) (hj : 1 ≤ j) :
    diffStencil unitImpulse l j = unitImpulse j := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (List.mem_cons_self ..)
    have hs : ∀ b ∈ l, 0 < b := fun b h => hl b (List.mem_cons_of_mem _ h)
    rw [diffStencil, ih hs j hj, ih hs (j + a) (by omega)]
    have z : unitImpulse (j + a) = 0 := by simp [unitImpulse]; omega
    rw [z, sub_zero]

/-! ### Symmetric cyclic-projection perturbation cancelling the first peak at `p` -/

/-- Multiply a formal sequence `c : ℕ → ℤ` by `(1 - X^a)`. -/
def mulOneSub (c : ℕ → ℤ) (a : ℕ) (j : ℕ) : ℤ :=
  c j - if a ≤ j then c (j - a) else 0

/-- Iterate multiplication by `(1 - X^a)` over a list of positive shifts `shifts`. -/
def applyShifts (c : ℕ → ℤ) : List ℕ → ℕ → ℤ
  | [], j => c j
  | a :: rest, j => mulOneSub (applyShifts c rest) a j

theorem apply_shifts_support_hi (c : ℕ → ℤ) (B : ℕ) (hc : ∀ j, B < j → c j = 0)
    (shifts : List ℕ) (j : ℕ) (hj : B + shifts.sum < j) :
    applyShifts c shifts j = 0 := by
  induction shifts generalizing j with
  | nil => exact hc j (by simpa using hj)
  | cons a rest ih =>
    simp only [applyShifts, mulOneSub, List.sum_cons] at *
    have h1 : applyShifts c rest j = 0 := ih j (by omega)
    rw [h1, zero_sub]
    split
    · rw [ih (j - a) (by omega), neg_zero]
    · simp

theorem apply_shifts_low (c : ℕ → ℤ) (p : ℕ) (shifts : List ℕ)
    (hmin : ∀ a ∈ shifts, p ≤ a) (hc : ∀ j, j < p → c j = 0)
    (j : ℕ) (hj : j < 2 * p) :
    applyShifts c shifts j = c j := by
  induction shifts generalizing j with
  | nil => rfl
  | cons a rest ih =>
    have ha : p ≤ a := hmin a (List.mem_cons_self ..)
    have hr : ∀ b ∈ rest, p ≤ b := fun b hb => hmin b (List.mem_cons_of_mem _ hb)
    simp only [applyShifts, mulOneSub]
    rw [ih hr j hj]
    split
    · rename_i hle
      have hlt : j - a < p := by omega
      rw [ih hr (j - a) (by omega), hc (j - a) hlt, sub_zero]
    · simp

/-- Symmetric perturbation `D(X) = U(X) + X^N U(X^{-1})` in coefficient coordinates. -/
def symPerturb (N : ℕ) (u : ℕ → ℤ) (j : ℕ) : ℤ :=
  u j + if j ≤ N then u (N - j) else 0

theorem sym_perturb_symm (N : ℕ) (u : ℕ → ℤ) (j : ℕ) (hj : j ≤ N) :
    symPerturb N u (N - j) = symPerturb N u j := by
  have h1 : N - j ≤ N := Nat.sub_le N j
  have h2 : N - (N - j) = j := Nat.sub_sub_self hj
  simp only [symPerturb, hj, h1, h2, ↓reduceIte]
  ring

/-- On `N = p * q`, if `U(X) = q X^p ∏ (1 - X^{a_ℓ})` with every shift `a_ℓ ≥ p` and
    total shift `S = ∑ a_ℓ` satisfying `3 * p + S ≤ N` (i.e. `q ≥ t R + 3`), then the
    symmetric perturbation `D(X) = U(X) + X^N U(X^{-1})` has coefficient `q` at `X^p`
    and `0` at every other position `j ∈ [0, 2p) \ {p}`. -/
theorem symmetric_perturbation_cancel (p q : ℕ) (hp : 0 < p) (shifts : List ℕ)
    (hmin : ∀ a ∈ shifts, p ≤ a) (hgap : 3 * p + shifts.sum ≤ p * q) :
    let u := applyShifts (fun j => if j = p then (q : ℤ) else 0) shifts
    symPerturb (p * q) u p = q ∧
    (∀ j, j < 2 * p → j ≠ p → symPerturb (p * q) u j = 0) := by
  intro u
  have hc_hi : ∀ j, p < j → (if j = p then (q : ℤ) else 0) = 0 := by
    intro j hj; simp; omega
  have hc_lo : ∀ j, j < p → (if j = p then (q : ℤ) else 0) = 0 := by
    intro j hj; simp; omega
  constructor
  · have hle : p ≤ p * q := by omega
    simp only [symPerturb, hle, ↓reduceIte]
    have hu1 : u p = (q : ℤ) := by
      have h := apply_shifts_low (fun j => if j = p then (q : ℤ) else 0) p shifts hmin hc_lo p
        (by omega)
      simpa [u] using h
    have hu2 : u (p * q - p) = 0 := by
      apply apply_shifts_support_hi _ p hc_hi shifts (p * q - p)
      omega
    rw [hu1, hu2, add_zero]
  · intro j hj hne
    have hle : j ≤ p * q := by omega
    simp only [symPerturb, hle, ↓reduceIte]
    have hu1 : u j = 0 := by
      have h := apply_shifts_low (fun k => if k = p then (q : ℤ) else 0) p shifts hmin hc_lo j hj
      simpa [u, hne] using h
    have hu2 : u (p * q - j) = 0 := by
      apply apply_shifts_support_hi _ p hc_hi shifts (p * q - j)
      omega
    rw [hu1, hu2, add_zero]

end BinomialPredicates
