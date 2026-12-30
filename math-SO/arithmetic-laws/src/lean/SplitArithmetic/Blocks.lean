import SplitArithmetic.Pairing

/-! Extend a negative square along a flag, one complementary block
at a time. The old part is never changed. -/
namespace SplitArithmetic.Flag
open Module
variable {W : Type} [AddCommGroup W] [Module ℚ W] {A C K : Submodule ℚ W}
  {d : ℚ}

theorem paste (T : End ℚ W) (g : Disjoint A K) (J : End ℚ K) :
    ∃ U : End ℚ W, (∀ x ∈ A, U x = T x) ∧ (∀ x : K, U x.val = (J x).val) := by
  let f : (A × K) →ₗ[ℚ] W := A.subtype.coprod K.subtype
  let t : (A × K) →ₗ[ℚ] W := (T ∘ₗ A.subtype).coprod (K.subtype ∘ₗ J)
  have k : f.ker ≤ t.ker := by
    rintro ⟨x,y⟩ h
    change x.val+y.val=0 at h
    have z : x.val = 0 := Submodule.disjoint_def.mp g x.val x.property
      (by rw [eq_neg_of_add_eq_zero_left h];exact K.neg_mem y.property)
    have w : y.val = 0 := by simpa [z] using h
    rw [show x = 0 from Subtype.ext z,show y = 0 from Subtype.ext w]
    exact map_zero t
  obtain ⟨U,e⟩ := factor f t k
  refine ⟨U,fun x u => ?_,fun y => ?_⟩
  · simpa [f,t] using e (⟨x,u⟩,0)
  simpa [f,t] using e (0,y)

theorem add_block (T : End ℚ W) (u : ∀ x ∈ A, T x ∈ A) (s : squaresOn d T A)
    (v : A ⊔ K = C) (g : Disjoint A K) {J : End ℚ K} (e : negative d J) :
    ∃ U : End ℚ W, (∀ x ∈ A, U x = T x) ∧
      (∀ x ∈ C, U x ∈ C) ∧ squaresOn d U C := by
  subst C
  obtain ⟨U,m,n⟩ := paste T g J
  refine ⟨U,m,?_,?_⟩
  · intro x h
    obtain ⟨a,b,k,o,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,m a b,n ⟨k,o⟩]
    exact Submodule.mem_sup.mpr ⟨T a,u _ b,_,(J ⟨k,o⟩).property,rfl⟩
  intro x h
  obtain ⟨a,b,k,o,rfl⟩ := Submodule.mem_sup.mp h
  have z := n ⟨k,o⟩
  change U k = _ at z
  rw [map_add,m a b,z,map_add,m _ (u _ b),s a b,n,e,smul_add]
  rfl

theorem extend_block [FiniteDimensional ℚ W] (T : End ℚ W) (l : A ≤ C)
    (u : ∀ x ∈ A, T x ∈ A) (s : squaresOn d T A) (ev : Even (finrank ℚ C - finrank ℚ A)) :
    ∃ U : End ℚ W, (∀ x ∈ A, U x = T x) ∧
      (∀ x ∈ C, U x ∈ C) ∧ squaresOn d U C := by
  obtain ⟨K,v,g⟩ := complement l
  have k := Submodule.finrank_sup_add_finrank_inf_eq A K
  rw [v,g.eq_bot,finrank_bot,add_zero] at k
  rw [k,Nat.add_sub_cancel_left] at ev
  obtain ⟨J,e⟩ := two_copies ev d
  exact add_block T u s v g e

end SplitArithmetic.Flag
