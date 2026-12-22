module

public import BeyondFixedMarks.Blocks

@[expose] public section

/-! Count occurrences of named steps in the expanded syntax tree. -/

noncomputable section
namespace BeyondFixedMarks
open ArithmeticProofFramework RankComparison

def leaves : {i : Type} → [Fintype i] → Form i → ℕ
  | _, _, .gen _ => 1
  | _, _, @SubmoduleEval.bot _ _ _ _ _ => 0
  | _, _, @SubmoduleEval.inf _ _ _ _ _ x y => leaves x + leaves y
  | _, _, @SubmoduleEval.sup _ _ _ _ _ x y => leaves x + leaves y
  | _, _, @SubmoduleEval.map _ _ _ _ _ _ _ _ x => leaves x
  | _, _, @SubmoduleEval.comap _ _ _ _ _ _ _ _ x => leaves x

theorem leaves_rename {i : Type} [Fintype i] (g : renamingGroup MixedAlphabetIndex)
    (x : Form i) : leaves (rename g x) = leaves x := by
  induction x <;> simp_all only [leaves,rename]

theorem leaves_block (x : Unary) (n : ℕ) : leaves (block x n) = n * leaves x := by
  induction n with
  | zero => simp [block,RankComparison.full,leaves]
  | succ k ih => simp only [block,leaves,fresh,leaves_rename,ih,Nat.succ_mul]

theorem leaves_append (x y : Unary) (m : ℕ) :
    leaves (appendBlocks x y m) = leaves x + m * leaves y := by
  induction m with
  | zero => simp [appendBlocks]
  | succ k ih => simp only [appendBlocks,leaves,fresh,leaves_rename,ih,Nat.succ_mul,add_assoc]

theorem leaves_chain (x : Unary) (s : Schedule) (n : ℕ) :
    leaves (chain x s n) = s.copies n * leaves x := by
  induction n with
  | zero => simp [chain,leaves,Schedule.copies]
  | succ k ih => rw [chain,leaves_append,ih,leaves_block,Schedule.copies_succ,add_mul,mul_assoc]

end BeyondFixedMarks
