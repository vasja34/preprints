module

public import FourChannels.Models

@[expose] public section
noncomputable section

namespace FourChannels
open Matrix Kind
open scoped ComplexOrder MatrixOrder

def uniformVector (D : Type) [Fintype D] : D → ℂ :=
  fun _ => (Real.sqrt (Fintype.card D) : ℂ)⁻¹

def uniformState (D : Type) [Fintype D] : Matrix D D ℂ :=
  vecMulVec (uniformVector D) (star (uniformVector D))

variable {D : Type} [Fintype D]

theorem uniform_entry (a b : D) :
    uniformState D a b = (Fintype.card D : ℂ)⁻¹ := by
  have e := Real.sq_sqrt (show 0 ≤ (Fintype.card D : ℝ) by positivity)
  have f : (Real.sqrt (Fintype.card D) : ℂ) ^ 2 = (Fintype.card D : ℂ) := by exact_mod_cast e
  simp [uniformState,vecMulVec_apply,uniformVector,← sq,f]

variable [Nonempty D]

theorem uniform_norm :
    star (uniformVector D) ⬝ᵥ uniformVector D = 1 := by
  have h : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have v (a : D) : star (uniformVector D) a * uniformVector D a = (Fintype.card D : ℂ)⁻¹ :=
    (mul_comm _ _).trans (uniform_entry a a)
  simp only [dotProduct,v]
  simp [h]

theorem uniform_rank : (uniformState D).rank = 1 := by
  have u : (uniformState D).rank ≤ 1 := rank_vecMulVec_le _ _
  obtain ⟨a⟩ := ‹Nonempty D›
  have e := (uniformState D).rank_submatrix_le (fun _ : Unit => a) (fun _ : Unit => a)
  have v : (uniformState D).submatrix (fun _ : Unit => a) (fun _ : Unit => a) =
      Matrix.diagonal (fun _ => (Fintype.card D : ℂ)⁻¹) := by
    ext i j : 1
    simp [uniform_entry,Subsingleton.elim i j]
  have h : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply le_antisymm u
  rw [v,Matrix.rank_diagonal] at e
  exact (Fintype.card_pos_iff.mpr ⟨⟨(),inv_ne_zero h⟩⟩).trans_le e

theorem pure_replacement [DecidableEq D] (X : Matrix D D ℂ) :
    operate (standard D uniform) X = X.trace • uniformState D ∧
    (uniformState D).PosSemidef ∧ (uniformState D).trace = 1 ∧
    uniformState D * uniformState D = uniformState D ∧ (uniformState D).rank = 1 := by
  refine ⟨?_,posSemidef_vecMulVec_self_star _,?_,?_,uniform_rank⟩
  · ext a b : 1
    rw [(action_formulas X).2.2.2]
    simp [uniform_entry,div_eq_mul_inv]
  · have h : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Matrix.trace,uniform_entry,h]
  · simp only [uniformState,vecMulVec_mul_vecMulVec,uniform_norm,one_smul]

end FourChannels
