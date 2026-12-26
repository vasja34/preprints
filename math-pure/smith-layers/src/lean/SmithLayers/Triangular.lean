module

public import SmithLayers.Endpoints

@[expose] public section

noncomputable section
namespace SmithLayers.Matching

open Finset Module
variable {I M : Type} [Fintype I] [AddCommGroup M]

theorem singles [DecidableEq I] (x : I → ℤ) : ∑ i, Pi.single i (x i) = x := by
  funext i
  simp [Finset.sum_apply,Finset.sum_pi_single]

theorem triangular (a : I → ℕ) (F : (I → ℤ) →ₗ[ℤ] (I → ℤ)) (b : Basis I ℤ (I → ℤ))
    (d : ∀ i, F (b i) i * F (b i) i = 1)
    (w : ∀ i j, i ≠ j → a i ≤ a j → F (b i) j = 0) :
    Function.Bijective F := by
  classical
  let H := F.range
  have one (i : I) : Pi.single i (1:ℤ) ∈ H := by
    induction i using (measure a).wf.induction with
    | h i ih =>
      let v := F (b i)
      let t := ∑ j ∈ univ.erase i, Pi.single j (v j)
      have m : t ∈ H := by
        apply H.sum_mem
        intro j z
        by_cases l : a j < a i
        · simpa only [←Pi.single_smul,smul_eq_mul,mul_one] using H.smul_mem (v j) (ih j l)
        have e : v j = 0 := w i j (mem_erase.mp z).1.symm (not_lt.mp l)
        simp [e]
      have e : v - t = Pi.single i (v i) := by
        have r := add_sum_erase univ (fun j => Pi.single j (v j)) (mem_univ i)
        exact sub_eq_iff_eq_add.mpr ((singles v).symm.trans r.symm)
      have y := H.sub_mem (show v ∈ H from ⟨b i,rfl⟩) m
      rw [e] at y
      have g := H.smul_mem (v i) y
      rw [←Pi.single_smul,smul_eq_mul,show v i*v i = 1 from d i] at g
      exact g
  have sur : Function.Surjective F := by
    intro x
    suffices x ∈ H from this
    rw [←singles x]
    exact H.sum_mem (fun i _ => by simpa only [←Pi.single_smul,smul_eq_mul,mul_one] using H.smul_mem (x i) (one i))
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism F sur,sur⟩

theorem integral_basis (e : M ≃ₗ[ℤ] (I → ℤ)) (a : I → ℕ) (f : I → M)
    (read : M →ₗ[ℤ] (I → ℤ)) (d : ∀ i, read (f i) i * read (f i) i = 1)
    (w : ∀ i j, i ≠ j → a i ≤ a j → read (f i) j = 0) :
    ∃ b : Basis I ℤ M, ∀ i, b i = f i := by
  let b := Pi.basisFun ℤ I
  let l := b.constr ℤ f
  have h (i : I) : l (b i) = f i := b.constr_basis ℤ f i
  have m := triangular a (read.comp l) b
    (fun i => by simp only [LinearMap.comp_apply,h,d])
    (fun i j g s => by rw [LinearMap.comp_apply,h,w i j g s])
  have bij : Function.Bijective read := by
    have s : Function.Surjective read := Function.Surjective.of_comp (g:=l) m.2
    have j := OrzechProperty.injective_of_surjective_endomorphism
      (read.comp e.symm.toLinearMap) (s.comp e.symm.surjective)
    refine ⟨fun x y p => ?_,s⟩
    apply e.injective
    apply j
    simpa using p
  have z : Function.Bijective l := by
    refine ⟨fun x y t => m.1 (congrArg read t),fun y => ?_⟩
    obtain ⟨x,p⟩ := m.2 (read y)
    exact ⟨x,bij.1 p⟩
  refine ⟨b.map (LinearEquiv.ofBijective l z),fun i => ?_⟩
  rw [Basis.map_apply]
  exact h i

end SmithLayers.Matching
