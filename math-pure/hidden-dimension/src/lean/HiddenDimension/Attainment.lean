module

public import HiddenDimension.Three

@[expose] public section

namespace ThreeLevels
open Atoms FlagRanks Module

def Fits (a b c d e f : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
  a+b+c+d+e+f = 1/2 ∧ b ≤ d+2*e ∧ c+e ≤ f

noncomputable def intensity (a b c d e f : ℝ) : Fin 8 → ℝ :=
  let u := min b d
  let v := max (b-d-e) 0
  let w := b-u-2*v
  ![a,d-u,f-c-e,u,c,e-w-v,w,v]

noncomputable def prob (a b c d e f : ℝ) (t : Fin 8) : ℝ :=
  dim (patterns t) * intensity a b c d e f t

variable {a b c d e f : ℝ}

theorem positive (h : Fits a b c d e f) (t : Fin 8) : 0 ≤ prob a b c d e f t := by
  apply mul_nonneg (by exact Nat.cast_nonneg _)
  obtain ⟨x,y,z,u,v,w,_,p,q⟩ := h
  fin_cases t <;> simp [intensity] <;> split_ands <;>
    first | linarith | (simp only [min_def,max_def]; split_ifs <;> linarith)

theorem formula (a b c d e f : ℝ) (i j : Fin 3) :
    ∑ t, intensity a b c d e f t * (patterns t i j:ℝ) = grid a b c d e f i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,patterns,grid,intensity]
  ring

theorem pattern_dim :
    (fun i => dim (patterns i)) = (![2,2,2,4,4,4,6,8] : Fin 8 → ℕ) := by
  funext i
  fin_cases i <;> decide +kernel

theorem total (h : Fits a b c d e f) : ∑ t, prob a b c d e f t = 1 := by
  have s := h.2.2.2.2.2.2.1
  unfold prob
  simp_rw [show ∀ i, dim (patterns i) = (![2,2,2,4,4,4,6,8] : Fin 8 → ℕ) i from congrFun pattern_dim]
  simp [Fin.sum_univ_succ,intensity]
  linarith

theorem cost (a b c d e f : ℝ) :
    ∑ t, (if 8 ≤ dim (patterns t) then prob a b c d e f t else 0) = 8*max (b-d-e) 0 := by
  unfold prob
  simp_rw [show ∀ i, dim (patterns i) = (![2,2,2,4,4,4,6,8] : Fin 8 → ℕ) i from congrFun pattern_dim]
  norm_num [Fin.sum_univ_succ,intensity]

end ThreeLevels
