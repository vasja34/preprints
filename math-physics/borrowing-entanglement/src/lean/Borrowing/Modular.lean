module

public import Borrowing.Ordered

@[expose] public section

/-! The image rank estimate uses a common subspace in every column. -/
noncomputable section
namespace Borrowing
open Finset

structure Dimension (E : Type*) [Lattice E] where
  size : E → ℝ
  mono : Monotone size
  modular : ∀ A B, size (A ⊔ B) + size (A ⊓ B) = size A + size B

variable {E F : Type*} [Lattice E] [Lattice F] {σ : Type*}

def ColumnMaps (δ : Dimension E) (ε : Dimension F) (v : σ → E → F) : Prop :=
  (∀ i, Monotone (v i)) ∧ ∀ i A B, A ≤ B →
    ε.size (v i B) - ε.size (v i A) ≤ δ.size B - δ.size A

theorem sup_increment (ε : Dimension F) {A B C D : F} (ha : A ≤ C) (hb : B ≤ D) :
    ε.size (C ⊔ D) - ε.size (A ⊔ B) ≤
      (ε.size C - ε.size A)+(ε.size D - ε.size B) := by
  linarith only [ε.modular A B,ε.modular C D,ε.mono (inf_le_inf ha hb)]

variable [OrderBot F]
theorem sup_increments (ε : Dimension F) {X Y : σ → F} (h : ∀ i, X i ≤ Y i) (s : Finset σ) :
    ε.size (s.sup Y) - ε.size (s.sup X) ≤ ∑ i ∈ s, (ε.size (Y i)-ε.size (X i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sup_insert,sup_insert]
    exact (sup_increment ε (h i) (sup_mono_fun fun j _ => h j)).trans (add_le_add_right ih _)

variable [Fintype σ]

def imageRank (ε : Dimension F) (v : σ → E → F) (U : σ → E) :=
  ε.size (univ.sup fun i => v i (U i))

theorem one_sided_images {δ : Dimension E} {ε : Dimension F} {v : σ → E → F}
    (hv : ColumnMaps δ ε v) {U V W : σ → E} (hu : ∀ i, W i ≤ U i) (hw : ∀ i, W i ≤ V i)
    {e : σ → ℝ} (h : ∀ i, δ.size (U i)-δ.size (W i) ≤ e i) :
    imageRank ε v U - imageRank ε v V ≤ ∑ i, e i := by
  have h1 : imageRank ε v W ≤ imageRank ε v V :=
    ε.mono (sup_mono_fun fun i _ => hv.1 i (hw i))
  apply (sub_le_sub_left h1 (imageRank ε v U)).trans
  apply (sup_increments ε (X:=fun i => v i (W i)) (Y:=fun i => v i (U i))
    (fun i => hv.1 i (hu i)) univ).trans
  exact sum_le_sum fun i _ => (hv.2 i _ _ (hu i)).trans (h i)

theorem rank_by_column {δ : Dimension E} {ε : Dimension F} {v : σ → E → F}
    (hv : ColumnMaps δ ε v) {U V : σ → E} {e : σ → ℝ}
    (h : ∀ i, δ.size (U i)-δ.size (U i ⊓ V i) ≤ e i ∧
      δ.size (V i)-δ.size (U i ⊓ V i) ≤ e i) :
    |imageRank ε v U - imageRank ε v V| ≤ ∑ i, e i :=
  abs_sub_le_iff.mpr
    ⟨one_sided_images hv (W:=fun i => U i ⊓ V i) (fun _ => inf_le_left)
      (fun _ => inf_le_right) (fun i => (h i).1),
     one_sided_images hv (W:=fun i => U i ⊓ V i) (fun _ => inf_le_right)
      (fun _ => inf_le_left) (fun i => (h i).2)⟩

end Borrowing
