module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace HiddenSigns


abbrev Cell := Fin 3 × Fin 3

def hor (f : Cell → ℝ) (i : Fin 3) := (f (i,0)+f (i,1)+f (i,2))/3
def vert (f : Cell → ℝ) (j : Fin 3) := (f (0,j)+f (1,j)+f (2,j))/3
def step (f : Cell → ℝ) (p : Cell) := hor f p.1 - vert f p.2

theorem signed_move (f : Cell → ℝ) (p : Cell) :
    3/4*step f p =
    ((f (p.1,0)+f (p.1,1)+f (p.1,2)-f p) -
      (f (0,p.2)+f (1,p.2)+f (2,p.2)-f p))/4 := by
  unfold step hor vert
  ring

def shift (f : Cell → ℝ) (p : Cell) :=
  (f p + f (p.1+1,p.2+1) + f (p.1+2,p.2+2)) / 3

theorem sign_three (x y z : ℝ) (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    1/9 ≤ ((x+y+z)/3)^2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hz with rfl|rfl <;> norm_num

theorem triple_energy (f : Cell → ℝ) (h : ∀ p, f p = 1 ∨ f p = -1) (p : Cell) :
    1/9 ≤ shift f p ^2 := sign_three _ _ _ (h p) (h _) (h _)

theorem shrink (f : Cell → ℝ) :
    (∑ p, step f p ^2) ≤ ∑ p, f p ^2 := by
  let a := (hor f 0 + hor f 1 + hor f 2)/3
  have q : 0 ≤ ∑ p : Cell, (f p - hor f p.1 - vert f p.2 + a)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have id : (∑ p, f p ^2) - ∑ p, step f p ^2 =
      9*a^2 + ∑ p : Cell, (f p - hor f p.1 - vert f p.2 + a)^2 := by
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,step,a,hor,vert]
    ring
  linarith only [id,q,sq_nonneg a]

theorem shift_orthogonal (f g : Cell → ℝ) : ∑ p, shift f p * step g p = 0 := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,shift,step,hor,vert]
  norm_num
  ring

theorem shift_norm (f : Cell → ℝ) :
    (∑ p, (f p - shift f p)^2) + ∑ p, shift f p ^2 = ∑ p, f p ^2 := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,shift]
  norm_num
  ring

theorem step_sub (f : Cell → ℝ) : step (fun p => f p - shift f p) = step f := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [step,hor,vert,shift] <;> ring


theorem centered_sign (f : Cell → ℝ) (h : ∀ p, f p = 1 ∨ f p = -1) :
    (∑ p, (f p - shift f p)^2) ≤ 8 := by
  have k : (∑ p, shift f p ^2) ≥ ∑ _ : Cell, (1/9:ℝ) :=
    Finset.sum_le_sum fun p _ => triple_energy f h p
  have u : (∑ p, f p ^2) = ∑ _ : Cell, (1:ℝ) := by
    apply Finset.sum_congr rfl
    intro p _
    rcases h p with q|q <;> norm_num [q]
  norm_num [Cell] at k u
  linarith [shift_norm f]

theorem step_sign (f : Cell → ℝ) (h : ∀ p, f p = 1 ∨ f p = -1) :
    (∑ p, step f p ^2) ≤ 8 := by
  have b := shrink (fun p => f p - shift f p)
  rw [step_sub] at b
  exact b.trans (centered_sign f h)

theorem step_pair (f g : Cell → ℝ) (h : ∀ p, f p = 1 ∨ f p = -1) :
    2 * (∑ p, f p * step g p) ≤ 8 + ∑ p, step g p ^2 := by
  have t : (∑ p, (2*(f p*step g p)-2*(shift f p*step g p))) ≤
      ∑ p, ((f p - shift f p)^2 + step g p ^2) := by
    apply Finset.sum_le_sum
    intro p _
    linarith [sq_nonneg (f p - shift f p - step g p)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,shift_orthogonal,
    Finset.sum_add_distrib] at t
  linarith [centered_sign f h]
end HiddenSigns
