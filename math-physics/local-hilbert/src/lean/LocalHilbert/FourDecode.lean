module

public import LocalHilbert.FourTables

/-! Decode both packed comparisons into trace inequalities on every
binary endomorphism. No floating point or external solver enters the proof. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four
open Finset

theorem fifteen (f : Fin 15 → ℕ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 +
    f 5 + f 6 + f 7 + f 8 + f 9 +
    f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,add_assoc]
  rfl

theorem column_sum (B : Mat 4) (f : Fin 15 → Vec 4 → ℕ) :
    ∑ i, f i (B (u i.succ)) =
    f 0 (B (u (1))) +
    f 1 (B (u (2))) +
    f 2 (B (u (1 ^^^ 2))) +
    f 3 (B (u (4))) +
    f 4 (B (u (1 ^^^ 4))) +
    f 5 (B (u (2 ^^^ 4))) +
    f 6 (B (u (1 ^^^ 2 ^^^ 4))) +
    f 7 (B (u (8))) +
    f 8 (B (u (1 ^^^ 8))) +
    f 9 (B (u (2 ^^^ 8))) +
    f 10 (B (u (1 ^^^ 2 ^^^ 8))) +
    f 11 (B (u (4 ^^^ 8))) +
    f 12 (B (u (1 ^^^ 4 ^^^ 8))) +
    f 13 (B (u (2 ^^^ 4 ^^^ 8))) +
    f 14 (B (u (1 ^^^ 2 ^^^ 4 ^^^ 8))) :=
  fifteen fun i => f i (B (u i.succ))

theorem packed (a b c d) :
    total dualTable a b c d =
      totalVotes meanTest (mat a b c d) + 512 * totalVotes floorTest (mat a b c d) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := columns a b c d
  rw [totalVotes,totalVotes,mul_sum,←sum_add_distrib]
  rw [column_sum _ (fun i x => charge meanTest i x + 512 * charge floorTest i x)]
  simp only [total,table_eq,u_xor,map_add,h₁,h₂,h₃,h₄]

theorem no_carry (B : Mat 4) : totalVotes meanTest B < 512 := by
  have hh (i : Fin 15) : charge meanTest i (B (u i.succ)) ≤ 16 := by
    obtain ⟨j,e⟩ := vec_all (B (u i.succ))
    rw [e]
    exact small_row i j
  refine lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => hh i)) ?_
  simp

theorem read_diag : ∀ a b c d, diag a b c d =
    pulse (u a 0 + u b 1 + u c 2 + u d 3) := by
  decide +kernel

theorem bit_sum : ∀ x y, pulse (x+y) = pulse x ^^^ pulse y := by
  decide +kernel

theorem comparison (B : Mat 4) :
    48 * (pulse (tr (B*1)) + pulse (tr (B*X)) + pulse (tr (B*(1+X)))) ≤ totalVotes meanTest B ∧
    216 * pulse (tr (B*1)) + 240 * (pulse (tr (B*X)) + pulse (tr (B*(1+X)))) ≤
      totalVotes floorTest B := by
  have hadd : tr (B*(1+X)) = tr (B*1) + tr (B*X) := by rw [mul_add,tr,tr,tr,map_add]
  rw [hadd,bit_sum]
  obtain ⟨a,b,c,d,rfl⟩ := mat_all B
  have he := exhaust a b c d
  unfold accepts at he
  have h := no_carry (mat a b c d)
  rw [packed,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h,zero_add,read_diag,read_diag,u_xor] at he
  obtain ⟨ha,hb,hc,hd⟩ := columns a b c d
  have h3 : u 3 = u 1 + u 2 := by decide +kernel
  rw [←mat_id,X,trace_cols,trace_cols,h3,map_add,ha,hb,hc,hd]
  exact he

end LocalHilbert.Four
