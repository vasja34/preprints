import Klein.Family.Conjugacy

/-! The twelve residue classes. Primality is imposed on p, not on its residue. -/
namespace Klein.Family
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def classes : List ℕ := [173,187,283,293,307,437,523,643,677,773,787,797]

def passes (p : ℕ) : Prop :=
  (p % 8 = 3 ∨ p % 8 = 5) ∧ (p % 12 = 5 ∨ p % 12 = 7) ∧
  (p % 5 = 2 ∨ p % 5 = 3) ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

instance (p : ℕ) : Decidable (passes p) := by unfold passes; infer_instance

theorem residue_table (n : ℕ) : passes n ↔ n % 840 ∈ classes := by
  have t : allI (n:=840) (fun i => decide (passes i.val ↔ i.val ∈ classes)) = true := by
    decide +kernel
  have h : passes (n%840) ↔ n%840 ∈ classes :=
    of_decide_eq_true (all_iff.mp t ⟨_, Nat.mod_lt n (by decide)⟩)
  unfold passes at *
  rwa [Nat.mod_mod_of_dvd n (by decide : 8 ∣ 840),Nat.mod_mod_of_dvd n (by decide : 12 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 5 ∣ 840),Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840)] at h

variable {p : ℕ} [Fact p.Prime] [Large p]

theorem residue_three : ¬IsSquare (3 : F p) ↔ p%12 = 5 ∨ p%12 = 7 := by
  have l : 7 < p := Large.gt
  have pr : p.Prime := Fact.out
  have m := pr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have q : p%3 ≠ 0 := by
    intro h
    exact (by omega : 3 ≠ p) (((Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left
      (by decide))
  have sq : IsSquare (p : ZMod 3) ↔ p%3 ≠ 2 := by
    have t : ∀ i : Fin 3, IsSquare (i.val : ZMod 3) ↔ i.val ≠ 2 := by decide +kernel
    have h : IsSquare ((p%3 : ℕ) : ZMod 3) ↔ p%3 ≠ 2 := t ⟨_,by omega⟩
    rwa [ZMod.natCast_mod] at h
  have s : IsSquare ((3 : ℕ) : ZMod p) = IsSquare (3 : F p) := by norm_num
  rw [← s]
  rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with a|a
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one a (by decide),sq]
    omega
  · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three a (by decide) (by omega),sq]
    omega

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem residue_five : ¬IsSquare (5 : F p) ↔ p%5 = 2 ∨ p%5 = 3 := by

  have l : 7 < p := Large.gt
  have s := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide) (by omega)
  have t : ∀ i : Fin 5, ¬IsSquare (i.val : ZMod 5) ↔ i.val = 2 ∨ i.val = 3 := by decide +kernel
  have h : ¬IsSquare ((p%5 : ℕ) : ZMod 5) ↔ p%5 = 2 ∨ p%5 = 3 := t ⟨_,by omega⟩
  rw [ZMod.natCast_mod,s] at h
  simpa using h

theorem residue_minus_seven : ¬IsSquare (-7 : F p) ↔ p%7 = 3 ∨ p%7 = 5 ∨ p%7 = 6 := by

  have l : 7 < p := Large.gt
  have m := (show p.Prime from Fact.out).mod_two_eq_one_iff_ne_two.mpr (by omega)
  have e : legendreSym p (-7) = legendreSym 7 p := by
    rw [show (-7 : ℤ) = -1 * ↑(7 : ℕ) by norm_num,legendreSym.mul,legendreSym.at_neg_one (by omega),
      ZMod.χ₄_eq_neg_one_pow m,legendreSym.quadratic_reciprocity' (p:=7) (q:=p) (by decide) (by omega),
      pow_mul,ZMod.neg_one_pow_div_two_of_three_mod_four (by decide : 7%4 = 3),
      ← mul_assoc,← sq,← pow_mul,mul_comm (p/2) 2,pow_mul]
    norm_num
  have t : ∀ i : Fin 7, ¬IsSquare (i.val : ZMod 7) ↔ i.val = 3 ∨ i.val = 5 ∨ i.val = 6 :=
    by decide +kernel
  have h : ¬IsSquare ((p%7 : ℕ) : ZMod 7) ↔ p%7 = 3 ∨ p%7 = 5 ∨ p%7 = 6 := t ⟨_,by omega⟩
  rw [ZMod.natCast_mod,← legendreSym.eq_neg_one_iff',← e,legendreSym.eq_neg_one_iff] at h
  simpa using h

theorem prime_classes : ((p%8 = 3 ∨ p%8 = 5) ∧ ¬SquareCase p) ↔ p % 840 ∈ classes := by
  rw [← residue_table,passes,SquareCase,not_or,not_or,residue_three,residue_five,residue_minus_seven]

omit [Fact p.Prime] [Large p] in
theorem first_possible (h : p % 840 ∈ classes) : 173 ≤ p := by
  have t : ∀ n ∈ classes, 173 ≤ n := by
    simp [classes]
  exact (t _ h).trans (Nat.mod_le _ _)

theorem congruence [Mixed p] (J : Subgroup (G p)) (e : J ≃* Equiv.Perm (Fin 4)) :
    (ExactThree (G p) (Conjugates J) ↔ p % 840 ∈ classes) ∧
    (ExactFour (G p) (Conjugates J) ↔ p % 840 ∉ classes) := by
  have t : ¬SquareCase p ↔ p % 840 ∈ classes :=
    Iff.trans (and_iff_right (Mixed.residue (p:=p))).symm prime_classes
  have r := (family_bounds J e).2.2
  exact ⟨r.1.trans t,r.2.trans (by rw [← t,not_not])⟩

end Klein.Family

