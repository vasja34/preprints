module

public import SmithLayers.Restart

@[expose] public section

noncomputable section
namespace SmithLayers.Euclid

open SmithLayers.Integral Matrix
variable {E B : Type} [DecidableEq E] [DecidableEq B] [Fintype E] [Fintype B]
  {M N : Matrix E B ℤ} {i : E} {j : B}

omit [DecidableEq E] in
theorem relabel {F D : Type} [Fintype F] [Fintype D] [DecidableEq D]
    (M : Matrix E B ℤ) (u : F ≃ E) (v : D ≃ B) : Reform M (M.submatrix u v) := by
  let f := fun (G : Type) (_ : AddCommGroup G) (x : B → G) (i : D) => x (v i)
  have a : Natural f := fun _ _ _ _ _ _ _ => rfl
  apply a.reform (v.symm.arrowCongr (Equiv.refl ℤ)).bijective
  intro G _ x
  have e (i : F) : act (M.submatrix u v) (f G inferInstance x) i = act M x (u i) :=
    Equiv.sum_comp v (fun b => M (u i) b • x b)
  simp only [funext_iff,Pi.zero_apply,e]
  exact ⟨fun h i => h (u i), fun h i => by simpa using h (u.symm i)⟩

abbrev Rest {X : Type} (x : X) := {y : X // y ≠ x}

def splitAt {X : Type} [DecidableEq X] (x : X) : Unit ⊕ Rest x ≃ X :=
  ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm).trans (Equiv.optionSubtypeNe x)

def lower (M : Matrix E B ℤ) (i : E) (j : B) : Matrix (Rest i) (Rest j) ℤ :=
  M.submatrix Subtype.val Subtype.val

def adjoin (d : ℤ) (M : Matrix E B ℤ) : Matrix (Unit ⊕ E) (Unit ⊕ B) ℤ :=
  Matrix.fromBlocks (Matrix.diagonal (fun _ => d)) 0 0 M

theorem separate (h : accepted M i j) : Reform M (adjoin (M i j) (lower M i j)) := by
  classical
  have e : M.submatrix (splitAt i) (splitAt j) = adjoin (M i j) (lower M i j) := by
    ext (a|a) (b|b)
    · rfl
    · exact h.2.2.1 _ b.property
    · exact h.2.1 _ a.property
    · rfl
  rw [← e]
  exact relabel _ _ _

omit [DecidableEq E] in
theorem attach_one {D : Type} [Fintype D] [DecidableEq D] {q : D → ℤ}
    (d : ℤ) (h : Reform M (Matrix.diagonal q)) :
    Reform (adjoin d M) (Matrix.diagonal (Sum.elim (fun _ : Unit => d) q)) := by
  obtain ⟨V,W,X,Y,v,w,x,y⟩ := h
  rw [← Matrix.fromBlocks_diagonal]
  refine ⟨Matrix.fromBlocks 1 0 0 V,Matrix.fromBlocks 1 0 0 W,
    Matrix.fromBlocks 1 0 0 X,Matrix.fromBlocks 1 0 0 Y,?_,?_,?_,?_⟩ <;>
    simp [adjoin,Matrix.fromBlocks_multiply,-Matrix.fromBlocks_diagonal,v,w,x,y]

end SmithLayers.Euclid
