module

public import SmithLayers.KernelMaximum
public import SmithLayers.NamedStep

@[expose] public section

noncomputable section
namespace SmithLayers.Weighted
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open SmithLayers.Integral Finset
open scoped ENNReal

open Pascal SmithLayers.Tensor
variable {n : ℕ}

theorem plain_counts (a : 1 ≤ n) (G : Type) [AddCommGroup G] :
    Nat.card (Solutions (cut n plain) G) =
      if n = 1 then Nat.card G ^ (Fintype.card (FreeTags n)+2) * killed G 2
      else if n = 2 then Nat.card G ^ (Fintype.card (FreeTags n)+1) * killed G 3 ^ 2
      else Nat.card G ^ Fintype.card (FreeTags n) * killed G (content (n+1)) ^ 2 *
        killed G ((content (n+1) * eps n : ℕ) : ℤ) := by
  rw [solution_count (cut_smith a),entries,pad_count,Fin.prod_univ_three]
  unfold baseEntries
  split_ifs <;> simp [killed_zero,pow_add] <;> ring

theorem modulo_four : Nat.card (Solutions (cut 1 plain) (ZMod 4)) = 512 := by
  rw [plain_counts (by decide),ite_eq_left rfl,free_size,killed_mod,
    Nat.card_eq_fintype_card (α := ZMod 4),ZMod.card]
  decide

theorem cut_field_two :
    (intMatrixCast (ZMod 2) (cut 1 plain)).rank = 7 ∧
    (intMatrixCast (ZMod 2) (total 1)).rank = 31 ∧
    (intMatrixCast ℚ (total 1)).rank = 32 := by
  rw [ambient_rank (by decide),ambient_rank (by decide),
    field_count (by decide),cut_rank (by decide),pivot_count,
    show Fintype.card (Labels 1) = _ from (shape 1 Empty).2]
  decide

theorem five_loss :
    (intMatrixCast (ZMod 5) (cut 4 plain)).rank = 594 ∧
    (intMatrixCast (ZMod 2) (cut 4 plain)).rank = 596 ∧
    (intMatrixCast (ZMod 5) (total 4)).rank = 1872 ∧
    (intMatrixCast (ZMod 2) (total 4)).rank = 1874 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [ambient_rank (by decide),ambient_rank (by decide),field_count (by decide),
    field_count (by decide),cut_five.1,cut_five.2.2.1,base_five]
  decide +kernel

theorem weights_three_four :
    (intMatrixCast ℚ (cut 2 plain)).rank = 37 ∧
    (intMatrixCast ℚ (cut 3 plain)).rank = 150 ∧
    (intMatrixCast ℚ (total 2)).rank = 123 ∧
    (intMatrixCast ℚ (total 3)).rank = 478 ∧
    baseEntries 2 = ![3,3,0] ∧ baseEntries 3 = ![2,2,2] := by
  rw [ambient_rank (by decide),ambient_rank (by decide),
    cut_rank (by decide),cut_rank (by decide),pivot_count,pivot_count,
    show Fintype.card (Labels 2) = _ from (shape 2 Empty).2,
    show Fintype.card (Labels 3) = _ from (shape 3 Empty).2]
  decide


end SmithLayers.Weighted
