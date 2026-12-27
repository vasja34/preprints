module

public import FieldView.Inverse
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Cost tests on the six invertible actions on three nonzero binary vectors.
One row consists of rotations, the other of reflections in the cyclic labels. -/
namespace FieldView
noncomputable section
open Finset

def sameRow (i j : ℝ) := i*(3-i) + j*(3-j)
def otherRow (i j : ℝ) := i*(3-j) + j*(3-i)

theorem cut_identity (i j : ℝ) : otherRow i j - sameRow i j = (i-j)^2 := by
  unfold otherRow sameRow
  ring

theorem cut_order (i j : ℝ) : sameRow i j ≤ otherRow i j :=
  sub_nonneg.mp ((cut_identity i j).symm ▸ sq_nonneg (i-j))

theorem all_cuts {ι : Type*} (S : Finset ι) (w i j : ι → ℝ)
    (h : ∀ x ∈ S, 0 ≤ w x) :
    (∑ x ∈ S, w x * sameRow (i x) (j x)) ≤ ∑ x ∈ S, w x * otherRow (i x) (j x) :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (cut_order _ _) (h x hx)

theorem no_shared_assignment {k : ℝ} (hk : 0 < k) :
    ¬ (6 * (2/k) ≤ 9 * (1/k)) := by
  intro h
  field_simp at h
  norm_num at h

theorem necessary_factor {k a b c : ℝ} (hk : 0 < k)
    (within : 6 * (2/k) ≤ a) (across : b ≤ 9 * (c/k)) (cuts : a ≤ b) :
    4/3 ≤ c := by
  have le := within.trans (cuts.trans across)
  field_simp at le
  linarith

/-- Number of agreements on nonzero vectors for two cyclic labelings. -/
def agreements (a b : Fin 3 → Fin 3) :=
  (univ.filter fun x => a x = b x).card

def turn (i x : Fin 3) : Fin 3 := x+i
def flip (i x : Fin 3) : Fin 3 := i-x

theorem rotations :
    ∀ i j : Fin 3, i ≠ j → agreements (turn i) (turn j) = 0 := by decide

theorem reflections :
    ∀ i j : Fin 3, i ≠ j → agreements (flip i) (flip j) = 0 := by decide

theorem between_rows :
    ∀ i j : Fin 3, agreements (turn i) (flip j) = 1 := by decide

/-- One of nine tests selects one element of either row. -/
def selects (x : Fin 3 × Fin 3) : Fin 3 ⊕ Fin 3 → Bool
  | .inl i => decide (x.1 = i)
  | .inr j => decide (x.2 = j)

def differences (i j : Fin 3 ⊕ Fin 3) : ℕ :=
  (univ.filter fun x : Fin 3 × Fin 3 =>
    selects x i ≠ selects x j).card

theorem six_choices : ∀ i j : Fin 3, i ≠ j →
    differences (.inl i) (.inl j) = 6 ∧ differences (.inr i) (.inr j) = 6 := by decide

theorem four_choices :
    ∀ i j : Fin 3, differences (.inl i) (.inr j) = 4 := by decide

theorem attain_six {k : ℝ} (hk : 0 < k) :
    6/9 * (3/k) = 2/k ∧ 4/9 * (3/k) = (4/3)*(1/k) ∧
      4/3 * (1/k) ≥ 1/k := by
  refine ⟨?_,?_,?_⟩
  · field_simp
    norm_num
  · field_simp
    norm_num
  · field_simp
    norm_num

theorem pair_cost {C r k : ℝ} (hk : 0 < k)
    (cal : normalized (2*k) (1/2) C = r * (1/2)) :
    C = r/k := by
  unfold normalized at cal
  rw [eq_div_iff hk.ne']
  linarith

end
end FieldView
