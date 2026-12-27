module

public import SmithEntropy.Synthesis
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section
noncomputable section

/-! Classify finite abelian groups using only the queried layers. First pass to positive prime-power summands, suppressing trivial coordinates. -/

namespace SmithEntropy.Layers

open Function Finset
variable {I J : Type} [Fintype I] [Fintype J]

def orderAt (q : Query) := q.1.val ^ (q.2+1)

theorem primaries (G : Type) [AddCommGroup G] [Finite G] :
    ∃ (I : Type) (_ : Fintype I) (a : I → Query),
      Nonempty (G ≃+ GroupOf (orderAt ∘ a)) := by
  classical
  obtain ⟨T,_,l,hl,w,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let d (i : T) := l i ^ w i
  let S := {i : T // 0 < w i}
  let a : S → Query := fun i => (⟨l i,hl i⟩,w i - 1)
  let f : GroupOf d →+ GroupOf (fun i : S => d i) := {
    toFun := fun x i => x i
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have bij : Bijective f := by
    constructor
    · intro x y h
      ext1 i
      by_cases z : 0 < w i
      · exact congrFun h ⟨i,z⟩
      · have eq : d i = 1 := by simp [d,Nat.eq_zero_of_not_pos z]
        have : Subsingleton (ZMod (d i)) := by rw [eq];infer_instance
        exact Subsingleton.elim _ _
    · intro y
      refine ⟨fun i => if h : 0 < w i then y ⟨i,h⟩ else 0,?_⟩
      ext1 i
      change (if h : 0 < w i.val then y ⟨i,h⟩ else 0) = y i
      rw [dite_eq_left i.property]
  have eq : orderAt ∘ a = (fun i : S => d i) := by
    ext1 i
    simp only [Function.comp_apply,orderAt,a,d,Nat.sub_add_cancel i.property]
  refine ⟨S,inferInstance,a,?_⟩
  rw [eq]
  exact ⟨(e.trans (DirectSum.addEquivProd _)).trans (AddEquiv.ofBijective f bij)⟩

theorem primary_count (a : I → Query) (p : Prime) (k : ℕ) :
    layer (GroupOf (orderAt ∘ a)) (p,k) =
      ∑ i, if (a i).1 = p ∧ k ≤ (a i).2 then 1 else 0 := by
  let : ∀ i, NeZero ((orderAt ∘ a) i) :=
    fun i => ⟨pow_ne_zero _ (a i).1.property.ne_zero⟩
  rw [read_levels, levels]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,orderAt, (a i).1.property.factorization_pow,Finsupp.single_apply,
    Subtype.ext_iff]
  split <;> split <;> split <;> grind

theorem exact_factors (a : I → Query) (p : Prime) (k : ℕ) :
    layer (GroupOf (orderAt ∘ a)) (p,k) =
      Fintype.card {i // a i = (p,k)} + layer (GroupOf (orderAt ∘ a)) (p,k+1) := by
  rw [primary_count,primary_count,Fintype.card_subtype,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases e : a i with ⟨l,b⟩
  by_cases h : l = p <;> simp [h]
  split <;> split <;> split <;> omega

end SmithEntropy.Layers
