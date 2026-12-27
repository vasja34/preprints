module

public import LocalHilbert.Certificate

/-! Binary coordinates and the three specified shifts of order four.
Columns and masks are written with the first coordinate in the low bit. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Four
open Finset

def u (j : Fin 16) : Vec 4 := fun i => if j.val.testBit i.val then 1 else 0

def row (i : Fin 4) : Form 4 := LinearMap.proj i

def phi (j : Fin 16) := u j 0 • row 0 + u j 1 • row 1 + u j 2 • row 2 + u j 3 • row 3

def mat (a b c d : Fin 16) : Mat 4 :=
  dyad (u a) (row 0) + dyad (u b) (row 1) + dyad (u c) (row 2) + dyad (u d) (row 3)

theorem expand (x : Vec 4) :
    x = x 0 • u 1 + x 1 • u 2 + x 2 • u 4 + x 3 • u 8 := by
  ext i
  fin_cases i <;> simp [u,Nat.testBit]

theorem vec_all (x : Vec 4) : ∃ i, x = u i := by
  have h : ∀ a b c d : Bit, ∃ i, a • u 1 + b • u 2 + c • u 4 + d • u 8 = u i := by
    decide +kernel
  rw [expand x]
  exact h _ _ _ _

theorem form_all (v : Form 4) : ∃ i, v = phi i := by
  let t : Vec 4 := ![v (u 1),v (u 2),v (u 4),v (u 8)]
  obtain ⟨i,h⟩ := vec_all t
  refine ⟨i,LinearMap.ext fun x => ?_⟩
  conv_lhs => rw [expand x]
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,phi,← h]
  change x 0 * v (u 1) + x 1 * v (u 2) + x 2 * v (u 4) + x 3 * v (u 8) =
    v (u 1) * x 0 + v (u 2) * x 1 + v (u 4) * x 2 + v (u 8) * x 3
  ring

theorem mat_all (B : Mat 4) : ∃ a b c d, B = mat a b c d := by
  obtain ⟨a,ha⟩ := vec_all (B (u 1))
  obtain ⟨b,hb⟩ := vec_all (B (u 2))
  obtain ⟨c,hc⟩ := vec_all (B (u 4))
  obtain ⟨d,hd⟩ := vec_all (B (u 8))
  refine ⟨a,b,c,d,LinearMap.ext fun x => ?_⟩
  conv_lhs => rw [expand x]
  rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,ha,hb,hc,hd]
  rfl

theorem mat_id : mat 1 2 4 8 = 1 := by
  exact LinearMap.ext fun x => (expand x).symm

theorem u_xor : ∀ i j, u (i ^^^ j) = u i + u j := by decide +kernel

def X := mat 2 4 8 3

def Z := mat 7 14 15 13

theorem inverse_columns :
    ∀ i : Fin 16, i ≠ 0 → X (u i) ≠ 0 ∧ (1+X : Mat 4) (u i) ≠ 0 := by
  decide +kernel

theorem all_full : rank (1 : Mat 4) = 4 ∧ rank X = 4 ∧ rank (1+X) = 4 := by
  have aux {B : Mat 4} (h : ∀ i, i ≠ 0 → B (u i) ≠ 0) : rank B = 4 := by
    have ht : LinearMap.ker B = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      obtain ⟨i,rfl⟩ := vec_all x
      have : i = 0 := by_contra fun hi => h i hi hx
      rw [this]
      decide +kernel
    have hd := dimensions B
    rw [ht,finrank_bot,add_zero] at hd
    exact hd
  exact ⟨rank_id _,aux fun i hi => (inverse_columns i hi).1,
    aux fun i hi => (inverse_columns i hi).2⟩

theorem trace_cols (B : Mat 4) (i j k l) :
    tr (B * mat i j k l) = B (u i) 0 + B (u j) 1 + B (u k) 2 + B (u l) 3 := by
  simp only [mat,mul_add,show ∀ V W : Mat 4, tr (V+W) = tr V + tr W from
    fun _ _ => map_add _ _ _,test]
  rfl

def direct (B : Mat 4) :=
  pulse (B (u 7) 0 + B (u 14) 1 + B (u 15) 2 + B (u 13) 3)

theorem direct_eq (B : Mat 4) : direct B = pulse (tr (B*Z)) := by
  rw [Z,trace_cols,direct]

theorem columns (a b c d) : mat a b c d (u 1) = u a ∧ mat a b c d (u 2) = u b ∧
    mat a b c d (u 4) = u c ∧ mat a b c d (u 8) = u d := by
  simp [mat, row, u, Nat.testBit]

end LocalHilbert.Four
