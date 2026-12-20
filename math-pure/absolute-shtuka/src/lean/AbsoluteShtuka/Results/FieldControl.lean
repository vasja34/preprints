module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
The finite control from ULAM.AI, Example 5.5. Algebraic ranks here are
computed in ordinary vector spaces. No line is asserted to be a reduction
of a global subspace of the arithmetic witness.
-/
noncomputable section
namespace AbsoluteShtuka.FieldControl
open scoped Classical

variable {K J : Type} [Field K]

/-- Matrix with two columns and rows indexed by J. -/
def test (a b : J → K) : (K × K) →ₗ[K] (J → K) where
  toFun z j := a j * z.1 + b j * z.2
  map_add' x y := by ext j; simp; ring
  map_smul' c x := by ext j; simp; ring

/-- Ordinary algebraic dimension of the image of the line spanned by (1,s). -/
def rank (s : K) (a b : J → K) : ℕ :=
  Module.finrank K ((Submodule.span K {(1, s)}).map (test a b))

theorem rank_formula (s : K) (a b : J → K) :
    rank s a b = if (fun j => a j + b j * s) = 0 then 0 else 1 := by
  classical
  have h : test a b (1, s) = fun j => a j + b j * s := by ext j; simp [test]
  rw [rank, Submodule.map_span, Set.image_singleton, h]
  split
  · next he => simp [he]
  · next he => exact finrank_span_singleton he

variable [CharP K 2]

/-- The line of slope one passes every two-column test, including zero rows. -/
theorem fixed_line (a b : J → K) :
    rank (1 : K) (fun j => a j ^ 2) (fun j => b j ^ 2) = rank 1 a b := by
  classical
  have equiv : (fun j => a j ^ 2 + b j ^ 2 * 1) = 0 ↔ (fun j => a j + b j * 1) = 0 := by
    simp only [mul_one, funext_iff, Pi.zero_apply, ← CharTwo.add_sq, sq_eq_zero_iff]
  rw [rank_formula, rank_formula, if_congr equiv rfl rfl]

/-- An extension-field slope changes from rank zero to rank one. -/
theorem moving_line (θ : K) (h : θ ^ 2 + θ + 1 = 0) :
    rank θ (fun _ : Unit => θ) (fun _ => 1) = 0 ∧
    rank θ (fun _ : Unit => θ ^ 2) (fun _ => (1 : K) ^ 2) = 1 := by
  have ne : θ ^ 2 + θ ≠ 0 := by
    intro he
    rw [he, zero_add] at h
    exact one_ne_zero h
  simp [rank_formula, funext_iff, CharTwo.add_self_eq_zero, ne]

/-- A nontrivial cube root exists in the field of order four. -/
theorem exists_slope : ∃ θ : GaloisField 2 2, θ ^ 2 + θ + 1 = 0 := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have lt : ({0, 1} : Finset F).card < (Finset.univ : Finset F).card := by
    simp [card, zero_ne_one]
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have cube := FiniteField.pow_card_sub_one_eq_one x hx.1
  rw [card] at cube
  change x ^ 3 = 1 at cube
  refine ⟨x, (mul_eq_zero.mp (show (x - 1) * (x ^ 2 + x + 1) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hx.2)⟩
  calc
    _ = x ^ 3 - 1 := by ring
    _ = 0 := sub_eq_zero.mpr cube

/-- The two ranks occur in the same field on the very same line. -/
theorem four_element_control :
    ∃ θ : GaloisField 2 2, θ ^ 2 + θ + 1 = 0 ∧
      rank θ (fun _ : Unit => θ) (fun _ => 1) = 0 ∧
      rank θ (fun _ : Unit => θ ^ 2) (fun _ => (1 : GaloisField 2 2) ^ 2) = 1 := by
  obtain ⟨θ, h⟩ := exists_slope
  exact ⟨θ, h, moving_line θ h⟩

end AbsoluteShtuka.FieldControl
