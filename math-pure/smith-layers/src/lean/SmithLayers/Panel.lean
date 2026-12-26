module

public import SmithLayers.Words

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral Finset
open scoped ENNReal

abbrev Tails (Z : Type) := Fin 3 ⊕ Z
abbrev Pairs (n : ℕ) := Σ i : Fin n, Fin (i.val + 1)
abbrev LowerTags (n : ℕ) := ↥((tags (2*(n+1)) n).erase ∅)
abbrev Pivots (n : ℕ) := Low n ⊕ LowerTags n
abbrev FreeTags (n : ℕ) := ↥(topTags (n+1))
abbrev Reduced (n : ℕ) (Z : Type) := Pivots n ⊕ FreeTags n ⊕ Tails Z

theorem pair_count (n : ℕ) : Fintype.card (Pairs n) = (n+1).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  induction n with
  | zero => decide
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (n+1) 1, Nat.choose_one_right, add_comm]

theorem lower_count (n : ℕ) : Fintype.card (LowerTags n) = (2*(n+1)).choose n - 1 := by
  rw [Fintype.card_coe,card_erase_of_mem (is_tag.mpr ⟨empty_subset _,good_empty,by simp⟩)]
  exact congrArg (· - 1) (tag_count (by omega))

theorem pivot_count (n : ℕ) :
    Fintype.card (Pivots n) = levels n + (2*(n+1)).choose n - 1 := by
  rw [Fintype.card_sum, low_count, lower_count]
  have a := Nat.choose_pos (n:=2*(n+1)) (k:=n) (by omega)
  omega

theorem free_size (n : ℕ) :
    Fintype.card (FreeTags n) = (2*(n+1)).choose (n+1) - (2*(n+1)).choose n := by
  rw [Fintype.card_coe, free_count, Nat.add_sub_cancel]

theorem same_columns (n : ℕ) (Z : Type) [Fintype Z] :
    Fintype.card (Reduced n Z) = Fintype.card (Cols n Z) := by
  rw [(shape n Z).2, Fintype.card_sum, pivot_count, Fintype.card_sum, free_size,
    Fintype.card_sum, Fintype.card_fin]
  have a := Nat.choose_pos (n:=2*(n+1)) (k:=n) (by omega)
  have b := Nat.choose_le_succ_of_lt_half_left (n:=2*(n+1)) (r:=n) (by omega)
  omega

variable {n : ℕ} {Z : Type}

def last (n d : ℕ) := (n+(n+1-d)).choose (n+1-d)

def lead (Z : Type) : Tails Z → ℤ := Sum.elim ![1,0,0] (fun _ => 0)

def tail (n : ℕ) (f : ℕ → Z → ℤ) (d : ℕ) : Tails Z → ℤ :=
  Sum.elim ![0,1,(last n d : ℤ)] (f d)

/-- This is the transpose of R(f). The first row at each d uses j = 0. -/
def panel (n : ℕ) (f : ℕ → Z → ℤ) : Matrix (Pairs n) (Tails Z) ℤ :=
  fun t =>
    let d := t.1.val + 1
    let j := t.2.val
    if j = 0 then (n+1).choose d • lead Z + (2*(n+1)).choose d • tail n f d
    else (2*(n+1)-j).choose (d-j) • tail n f d - (n+1-j).choose (d-j) • tail n f j

variable {G : Type} [AddCommGroup G] [Fintype Z]

def value (n : ℕ) (f : ℕ → Z → ℤ) (w : Tails Z → G) (d : ℕ) :=
  (w (.inl 1) + last n d • w (.inl 2)) + ∑ z, f d z • w (.inr z)

theorem evaluate_lead (w : Tails Z → G) : evaluate w (lead Z) = w (.inl 0) := by
  change (∑ b, lead Z b • w b) = _
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, lead]

theorem evaluate_tail (f : ℕ → Z → ℤ) (w : Tails Z → G) (d : ℕ) :
    evaluate w (tail n f d) = value n f w d := by
  change (∑ b, tail n f d b • w b) = _
  simp [Fintype.sum_sum_type, Fin.sum_univ_three, tail, value]

theorem panel_eval (f : ℕ → Z → ℤ) (w : Tails Z → G) (t : Pairs n) :
    act (panel n f) w t =
      let d := t.1.val + 1
      let j := t.2.val
      if j = 0 then (n+1).choose d • w (.inl 0) + (2*(n+1)).choose d • value n f w d
      else (2*(n+1)-j).choose (d-j) • value n f w d -
        (n+1-j).choose (d-j) • value n f w j := by
  change evaluate w (panel n f t) = _
  simp only [panel]
  split <;> simp only [map_add, map_sub, map_nsmul, evaluate_lead, evaluate_tail]

theorem panel_test (n : ℕ) (f : ℕ → Z → ℤ) (w : Tails Z → G) :
    act (panel n f) w = 0 ↔ reduced (n+1) (w (.inl 0)) (value n f w) := by
  constructor
  · intro e
    constructor
    · intro d a b
      let t : Pairs n := ⟨⟨d-1, by omega⟩,0⟩
      have h := congrFun e t
      rw [panel_eval] at h
      simpa only [t, Fin.val_zero, ↓reduceIte, Nat.sub_add_cancel a, Pi.zero_apply] using h
    intro j d a b c
    let t : Pairs n := ⟨⟨d-1, by omega⟩,⟨j,by simp; omega⟩⟩
    have h := congrFun e t
    rw [panel_eval] at h
    simpa only [t,Nat.ne_of_gt a, ↓reduceIte,Nat.sub_add_cancel (by omega : 1 ≤ d),
      sub_eq_zero,Pi.zero_apply] using h
  rintro ⟨a,b⟩
  funext t
  rw [panel_eval, Pi.zero_apply]
  dsimp only
  split
  · exact a _ (Nat.succ_pos _) (Nat.succ_lt_succ t.1.isLt)
  · exact sub_eq_zero.mpr (b _ _ (Nat.pos_of_ne_zero ‹_›) t.2.isLt (Nat.succ_lt_succ t.1.isLt))

end SmithLayers.Weighted
