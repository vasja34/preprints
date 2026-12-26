module

public import SmithLayers.PinRatio
public import SmithLayers.LostPin
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

noncomputable section
namespace SmithLayers.Pins

open SmithLayers.Integral
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N] {p : Chain n}
variable (A B C : AddSubgroup M)

theorem finite_pins [Module.Finite ℤ M] (p : Chain n) (i : Fin (n+1)) :
    Finite (Ratio A B C p i) := by
  let _ := Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ M)
  let _ := IsAddFG.of_injective (domain A B C).subtype (domain A B C).subtype_injective
  let _ := IsAddFG.of_surjective _ (QuotientAddGroup.mk'_surjective (old A B C))
  let _ := IsAddFG.of_surjective _ (QuotientAddGroup.mk'_surjective (multiples (Defect A B C) (p.a i)))
  have v : IsAddTorsion (Mod (Defect A B C) (p.a i)) := by
    intro x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (multiples (Defect A B C) (p.a i)) x
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p.a i,chain_pos p i,?_⟩
    rw [← map_nsmul]
    exact (mod_zero _ _).mpr ⟨z,rfl⟩
  let _ := AddCommGroup.finite_of_fg_isAddTorsion _ v
  exact Finite.of_equiv _ (two_pins A B C p i).symm.toEquiv

open Finset
variable {I : Type} [Fintype I] {q : I → ℕ} {d : ℕ}

theorem first_second (e : Defect A B C ≃+ Model q d) (h : ∀ i, q i ≠ 0)
    (l : Nat.Primes) (j : ℕ) :
    let f := measured A B C l
    f 0 = 0 ∧
    f (j+1) - f j = d + (univ.filter fun i => j < exps q l i).card ∧
    2*f (j+1) - f j - f (j+2) = (univ.filter fun i => exps q l i = j+1).card := by
  simp only [profile A B C e h]
  refine ⟨origin _ _,?_,?_⟩
  · rw [increment,Nat.add_sub_cancel_left]
  rw [two_mul,frequency]
  omega

theorem read_complete {r : ℕ} {u : Fin r → ℕ} (e : Defect A B C ≃+ Model u d)
    (h : ∀ i, u i ≠ 0) (s : ∀ i j, i ≤ j → u i ∣ u j) (P : Finset ℕ)
    (cover : ∀ i, (u i).primeFactors ⊆ P) (k : Nat.Primes → ℕ)
    (done : ∀ p : Nat.Primes, p.val ∈ P →
      measured A B C p (k p + 1) = measured A B C p (k p) + d) (i : Fin r) :
    (∏ b ∈ P, b ^ recoverPrime i d k (measured A B C) b) = u i :=
  global_recovery h s P cover k _ (fun p => funext (profile A B C e h p)) done i

end SmithLayers.Pins
