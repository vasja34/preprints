module

public import BeyondFixedMarks.Windows

@[expose] public section

/-! A finite grid explains the product without any geometric assumption. -/

noncomputable section
namespace BeyondFixedMarks.Grids

variable {α : Type} [Fintype α] (f : α → Prop) [DecidablePred f]

def won (n : ℕ) (x : Fin n → α) : Prop := ∀ j, f (x j)

instance decidableWin (n : ℕ) : DecidablePred (won f n) := fun x =>
  inferInstanceAs (Decidable (∀ j, f (x j)))

abbrev Losers (n m : ℕ) := Fin m → {x : Fin n → α // ¬ won f n x}

theorem block_count (n : ℕ) :
    Fintype.card {x : Fin n → α // won f n x} = Fintype.card {x // f x} ^ n := by
  let e : {x : Fin n → α // won f n x} ≃ (Fin n → {x // f x}) :=
    ⟨fun x j => ⟨x.val j,x.property j⟩,fun y => ⟨fun j => (y j).val, fun j => (y j).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]

theorem missing_count (n m : ℕ) :
    Fintype.card (Losers f n m) = (Fintype.card α ^ n - Fintype.card {x // f x} ^ n) ^ m := by
  unfold Losers
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_subtype_compl,block_count,
    Fintype.card_fun,Fintype.card_fin]

theorem missing_fraction [Nonempty α] (n m : ℕ) :
    (Fintype.card (Losers f n m) : ℝ) / Fintype.card (Fin m → Fin n → α) =
    1 - response ((Fintype.card {x // f x} : ℝ) / Fintype.card α) n m := by
  have u := Fintype.card_subtype_le f
  have b : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [missing_count,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_sub (Nat.pow_le_pow_left u n),Nat.cast_pow,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow,← div_pow,sub_div,div_self (pow_pos b _).ne',response,
    sub_sub_cancel,div_pow]

end BeyondFixedMarks.Grids
