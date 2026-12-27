module

public import SmithEntropy.Examples

@[expose] public section
noncomputable section

/-! A signed last column changes both determinants while leaving the first measurement intact. -/

namespace SmithEntropy.Examples

open SmithEntropy.Flag Probe Layers
open scoped Classical

def signed : Matrix (Fin 3) (Fin 2) ℤ := !![1,2;1,-1;2,1]

theorem start_same (u : Fin 3 → Prop) (k : ℕ) (hk : k ≤ 1) :
    space u signed k = space u (columns 2) k := by
  unfold space
  congr 1
  apply Set.EqOn.image_eq
  rintro (j|i) h
  · rfl
  · have e : i.val < k := h
    have z : i = 0 := Fin.ext (by simp;omega)
    subst i
    ext l;fin_cases l <;> rfl

theorem same_first {I J G : Type} [AddCommGroup G] (g : Gluing I J G) :
    g.jump left right signed 0 = Nat.card (killed G 2) := by
  rw [← first_index g 2]
  have e (k : ℕ) (hk : k ≤ 1) : g.restricted left right signed k =
      g.restricted left right (columns 2) k := by
    rw [Gluing.restricted,Gluing.restricted,ambientFlag,ambientFlag,sat,sat,
        start_same _ _ hk,start_same _ _ hk]; rfl
  change ((g.restricted _ _ _ 0) ⊔ g.lattice.map (column signed I J 0)).relIndex
      (g.restricted _ _ _ 1) = _
  have col_eq : column signed I J 0 = column (columns 2) I J 0 := by
    ext a l k <;> fin_cases k <;> rfl
  rw [e 0 (by decide),e 1 (by decide),col_eq]
  rfl

theorem signed_full (u : Fin 3 → Prop) {j l : Fin 3} (a : j < 2) (b : l < 2)
    (diff : j ≠ l) (h : ∀ i, u i ↔ i = j) : complete u signed := by
  have st : space u signed 2 = (Submodule.span ℚ {col signed (.inr 1)}) ⊔
      ((Submodule.span ℚ {col signed (.inr 0)}) ⊔ space u signed 0) :=
    (space_step u _ (1:Fin 2)).trans (congrArg _ (space_step u _ (0:Fin 2)))
  apply top_unique
  intro x _
  let t := (x 2 - 2 * x l) / (1 - 2 * (signed l 1 : ℚ))
  let v := x l - t * (signed l 1 : ℚ)
  have init : col signed (.inl j) ∈ space u signed 0 :=
    Submodule.subset_span ⟨.inl j,(h j).mpr rfl,rfl⟩
  rw [st,Submodule.mem_sup]
  refine ⟨_,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,_,Submodule.mem_sup.mpr
    ⟨_,Submodule.mem_span_singleton.mpr ⟨v,rfl⟩,_,
      Submodule.smul_mem _ (x j - t * (signed j 1 : ℚ) - v) init,rfl⟩,?_⟩
  rw [axis]
  ext r
  clear init st h
  fin_cases j <;> fin_cases l <;> simp_all <;>
    fin_cases r <;> norm_num [col,rat,vector,signed,v,t,Pi.single_apply] <;> ring

end SmithEntropy.Examples
