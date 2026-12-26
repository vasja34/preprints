module

public import SmithLayers.Shears

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}

def quotients {T : Type} [DecidableEq T] (i : T) (x : T → ℤ) (a : T) :=
  if a = i then 0 else -(x a).tdiv (x i)

def sweep (M : Matrix E B ℤ) (i : E) (j : B) :=
  shear i (quotients i (M.col j)) * M * (shear j (quotients j (M i))).transpose

theorem swept (M : Matrix E B ℤ) (i : E) (j : B) :
    Reform M (sweep M i j) :=
  (row_equiv M i _ (by simp [quotients])).trans (col_equiv _ j _ (by simp [quotients]))

theorem remainder (x y : ℤ) : x + -(x.tdiv y * y) = x.tmod y := by
  rw [Int.tmod_def]
  ring

theorem sweep_at (M : Matrix E B ℤ) (i : E) (j : B) :
    sweep M i j i j = M i j := by
  simp [sweep,apply_col,apply_row,quotients]

theorem sweep_column (M : Matrix E B ℤ) (i : E) (j : B) (a : E) (ne : a ≠ i) :
    sweep M i j a j = (M a j).tmod (M i j) := by
  simp [sweep,apply_col,apply_row,quotients,ne,col,remainder]

theorem sweep_row (M : Matrix E B ℤ) (i : E) (j : B) (b : B) (ne : b ≠ j) :
    sweep M i j i b = (M i b).tmod (M i j) := by
  simp [sweep,apply_col,apply_row,quotients,ne,remainder]

def accepted (M : Matrix E B ℤ) (i : E) (j : B) : Prop :=
  M i j ≠ 0 ∧ (∀ a, a ≠ i → M a j = 0) ∧ (∀ b, b ≠ j → M i b = 0) ∧
  ∀ a b, M i j ∣ M a b

def smaller (M N : Matrix E B ℤ) (i : E) (j : B) : Prop :=
  Reform M N ∧ ∃ a b, N a b ≠ 0 ∧ (N a b).natAbs < (M i j).natAbs

theorem strict (x y : ℤ) (ny : y ≠ 0) :
    (x.tmod y).natAbs < y.natAbs := by
  rw [Int.natAbs_tmod]
  exact Nat.mod_lt _ (Int.natAbs_pos.mpr ny)

end SmithLayers.Euclid
