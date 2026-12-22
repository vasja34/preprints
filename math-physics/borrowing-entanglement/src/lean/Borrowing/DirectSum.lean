module

public import Borrowing.Modular

@[expose] public section

/-! Product lattices allow disjoint output coordinates and weighted dimensions. -/
noncomputable section
namespace Borrowing
open Finset

variable {H σ : Type*} [Lattice H] [Fintype σ]

def weightedDimension (δ : Dimension H) (p : σ → ℝ) (hp : ∀ i, 0 ≤ p i) :
    Dimension (σ → H) where
  size A := ∑ i, p i * δ.size (A i)
  mono _ _ h := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (δ.mono (h i)) (hp i)
  modular A B := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_add,← mul_add,Pi.sup_apply,Pi.inf_apply,δ.modular]

variable {J : Type*} [Lattice J] {κ : Type*}
theorem weighted_columns {δ : Dimension H} {ε : Dimension J} {v : κ → σ → H → J}
    (hv : ∀ j, ColumnMaps δ ε (fun i => v i j)) (p : σ → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ColumnMaps (weightedDimension δ p hp) (weightedDimension ε p hp)
      (fun i A j => v i j (A j)) := by
  refine ⟨fun i _ _ h j => (hv j).1 i (h j),?_⟩
  intro i A B h
  simp only [weightedDimension,← sum_sub_distrib]
  exact sum_le_sum fun j _ => by
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left ((hv j).2 i _ _ (h j)) (hp j)

variable [OrderBot H] [DecidableEq σ]

def maskColumn (U : σ → H) (i : σ) (A : H) (j : σ) := if i = j then A ⊓ U i else ⊥

def totalDimension (δ : Dimension H) (σ : Type*) [Fintype σ] : Dimension (σ → H) :=
  weightedDimension δ (fun _ => 1) (fun _ => zero_le_one)

theorem mask_size (δ : Dimension H) (U : σ → H) (i : σ) (A : H) :
    (totalDimension δ σ).size (maskColumn U i A) =
      δ.size (A ⊓ U i) + ∑ _j ∈ univ.erase i, δ.size (⊥ : H) := by
  simp only [totalDimension,weightedDimension,one_mul]
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [maskColumn,ite_true]
  exact congrArg _ (sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj).symm])

theorem mask_columns (δ : Dimension H) (U : σ → H) :
    ColumnMaps δ (totalDimension δ σ) (maskColumn U) := by
  constructor
  · intro i A B h j
    unfold maskColumn
    split
    · exact inf_le_inf_right _ h
    · exact le_rfl
  intro i A B h
  rw [mask_size,mask_size]
  linarith only [δ.modular A (U i),δ.modular B (U i),δ.mono (sup_le_sup_right h (U i))]

theorem mask_total (δ : Dimension H) (U V : σ → H) :
    imageRank (totalDimension δ σ) (maskColumn U) V = ∑ i, δ.size (V i ⊓ U i) := by
  have hf : (univ.sup fun i => maskColumn U i (V i)) = fun i => V i ⊓ U i := by
    apply le_antisymm
    · refine Finset.sup_le ?_
      intro i _ j
      by_cases h : i = j
      · subst j
        simp [maskColumn]
      · simp [maskColumn,h]
    intro i
    have h := Finset.le_sup (f:=fun j => maskColumn U j (V j)) (mem_univ i)
    simpa [maskColumn] using h i
  rw [imageRank,hf]
  simp [totalDimension,weightedDimension]

end Borrowing
