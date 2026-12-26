module

public import SmithLayers.Axes

@[expose] public section

noncomputable section
namespace SmithLayers.Controls

open SmithLayers.Integral SmithLayers.Weighted Matrix
variable {n h : ℕ}

/-- The three actual rows of the array, with the empty additional index suppressed. -/
def rows (n : ℕ) : Matrix (Fin 3) (Pairs n) ℤ := (panel n plain).transpose.submatrix Sum.inl id

def edge (b : 3 ≤ n) : Pairs n := ⟨⟨0,by omega⟩,0⟩

def adj (_b : 3 ≤ n) (u : 0 < h) (v : h < n) : Pairs n :=
  ⟨⟨n-h,by omega⟩,⟨n-h,by simp⟩⟩

theorem first_column (b : 3 ≤ n) : rows n 0 (edge b) = n+1 := by
  simp [rows,edge,panel,lead,Weighted.tail]

theorem near_columns (b : 3 ≤ n) (u : 0 < h) (v : h < n) :
    rows n 0 (adj b u v) = 0 ∧ rows n 1 (adj b u v) = n+1 ∧
      rows n 2 (adj b u v) = (n+h).choose h := by
  have t := tail_product n h 1 Nat.one_pos
  rw [Nat.choose_one_right,Nat.choose_one_right,Nat.sub_self,Nat.choose_zero_right,mul_one] at t
  simp only [rows,submatrix_apply,id_eq,transpose_apply,adj,panel,
    show n-h ≠ 0 from Nat.sub_ne_zero_of_lt v,↓reduceIte,
    show n-h+1-(n-h)=1 by omega,Nat.choose_one_right,show n+1-(n-h)=h+1 by omega,
    show 2*(n+1)-(n-h)=n+1+h+1 by omega,
    Weighted.tail,Weighted.last,show n+1-(n-h+1)=h by omega,
    Pi.sub_apply,nsmul_eq_mul]
  simp [← Nat.add_assoc]
  have k := congrArg (Nat.cast : ℕ → ℤ) t
  push_cast at k
  linarith

def chosen (b : 3 ≤ n) : Fin 3 → Pairs n :=
  ![edge b,adj b (h:=1) (by decide) (by omega),adj b (h:=2) (by decide) (by omega)]

def modulus (n : ℕ) := (n+1)^2 * (n+1).choose 2

theorem det_anchor (b : 3 ≤ n) :
    ((rows n).submatrix id (chosen b)).det = (modulus n : ℤ) := by
  obtain ⟨p,u,v⟩ := near_columns b (h:=1) (by decide) (by omega)
  obtain ⟨q,w,g⟩ := near_columns b (h:=2) (by decide) (by omega)
  rw [det_fin_three]
  simp [chosen,first_column,p,q,u,v,w,g,modulus]
  rw [show (n+2).choose 2 = (n+1)+(n+1).choose 2 by
    rw [Nat.choose_succ_succ (n+1) 1,Nat.choose_one_right]]
  push_cast
  ring

end SmithLayers.Controls
