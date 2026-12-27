module

public import FourChannels.Addresses

@[expose] public section
noncomputable section

/-! A real symmetric Choi perturbation makes every complex entry query
a single real constraint. Include the missing trace constraints explicitly. -/

namespace FourChannels
open Finset
variable {D : Type} [Fintype D] [LinearOrder D]

def orient (x : Quad D) : ↥(upper D) :=
  if h : x ∈ upper D then ⟨x,h⟩ else
    ⟨x.rev,by simp only [upper_mem,Quad.rev] at *; grind⟩

theorem orient_id (x : ↥(upper D)) : orient x = x := by
  simp [orient, x.property]

theorem orient_rev (x : Quad D) : orient x.rev = orient x := by
  apply Subtype.ext
  unfold orient
  split_ifs with h g
  · simp only [upper_mem,Quad.rev] at h g
    obtain ⟨a,b,i,j⟩ := x
    simp only [Quad.rev] at *
    grind
  · rfl
  · rfl
  · rename_i f
    simp [Quad.rev] at h f
    grind

def equations (Q : Finset (Quad D)) :
    (↥(upper D) → ℝ) →ₗ[ℝ] ((↥Q → ℝ) × (↥(diagonalIndices D) → ℝ)) where
  toFun v := (fun x => v (orient x), fun p => ∑ a : D, v (orient ⟨a,a,p.val.1,p.val.2⟩))
  map_add' u v := by
    ext <;> simp [sum_add_distrib]
  map_smul' c v := by
    ext <;> simp [mul_sum]

theorem invisible (Q : Finset (Quad D))
    (hn : 2*Q.card + Fintype.card D < Fintype.card D ^ 4) :
    ∃ v : Quad D → ℝ, v ≠ 0 ∧ (∀ x, v x.rev = v x) ∧
      (∀ i j, ∑ a, v ⟨a,a,i,j⟩ = 0) ∧ ∀ x ∈ Q, v x = 0 := by
  have hdim : (LinearMap.ker (equations Q)) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    have a := count_diagonal (D := D)
    have b := count_upper (D := D)
    omega
  obtain ⟨v,hv,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdim
  have he := LinearMap.mem_ker.mp hv
  have h₁ : ∀ x : ↥Q, v (orient x) = 0 := congrFun (congrArg Prod.fst he)
  have h₂ : ∀ p : ↥(diagonalIndices D), ∑ a : D, v (orient ⟨a,a,p.val.1,p.val.2⟩) = 0 :=
    congrFun (congrArg Prod.snd he)
  refine ⟨fun x => v (orient x),?_,fun x => congrArg v (orient_rev x),?_,fun x hx => h₁ ⟨x,hx⟩⟩
  · intro e
    apply hz
    funext x
    simpa only [orient_id,Pi.zero_apply] using congrFun e x.val
  · intro i j
    rcases le_total i j with hij | hji
    · exact h₂ ⟨(i,j),by simp [diagonalIndices,hij]⟩
    · have e : (∑ a : D, v (orient ⟨a,a,i,j⟩)) = ∑ a : D, v (orient ⟨a,a,j,i⟩) :=
        sum_congr rfl fun a _ => congrArg v (orient_rev ⟨a,a,j,i⟩)
      exact e.trans (h₂ ⟨(j,i),by simp [diagonalIndices,hji]⟩)

end FourChannels
