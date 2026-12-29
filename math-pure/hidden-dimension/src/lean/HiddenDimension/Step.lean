module

public import HiddenDimension.Extend

@[expose] public section

namespace Opposite
open Module Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {r : ℕ} {X X' E D : Submodule K V}

theorem kernel_compl {Y : Submodule K V} (hx : X ⊔ Y = ⊤)
    (f : V →ₗ[K] ↥(X ⊓ Y))
    (fix : ∀ w : ↥(X ⊓ Y), f w = w) : IsCompl X (Y ⊓ LinearMap.ker f) := by
  refine isCompl_iff.mpr ⟨disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
  · intro x a z
    let w : ↥(X ⊓ Y) := ⟨x,a,z.1⟩
    have u : w = 0 := (fix w).symm.trans (LinearMap.mem_ker.mp z.2)
    exact congrArg Subtype.val u
  · apply top_unique
    intro x _
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (show x ∈ X ⊔ Y by simp [hx])
    refine mem_sup.mpr ⟨a+f b,X.add_mem ha (f b).property.1,b-f b,
        ⟨Y.sub_mem hb (f b).property.2,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · rw [map_sub,fix,sub_self]
    · abel

variable [FiniteDimensional K V]

theorem relative_dimension {Y : Submodule K V} (hx : X' ≤ X) (h : IsCompl X' Y) :
    finrank K ↥(X ⊓ Y) = finrank K X - finrank K X' := by
  have t := X.finrank_sup_add_finrank_inf_eq Y
  have a : X ⊔ Y = ⊤ := top_unique (h.sup_eq_top ▸ sup_le_sup hx le_rfl)
  rw [a,finrank_top] at t
  have k := Submodule.finrank_add_eq_of_isCompl h
  omega

/-- One backwards step from a prescribed family at the later cut. -/
theorem descend (hr : 0 < r) (Y : Fin r → Submodule K V)
    (hx : X' ≤ X) (hy : ∀ i, IsCompl X' (Y i)) (hd : (⨅ i, Y i) = D)
    (he : E ≤ D) (dis : Disjoint E X)
    (cap : finrank K D ≤ finrank K E + r * (finrank K X - finrank K X')) :
    ∃ Z : Fin r → Submodule K V,
      (∀ i, Z i ≤ Y i) ∧ (∀ i, IsCompl X (Z i)) ∧ (⨅ i, Z i) = E := by
  let H := fun i => X ⊓ Y i
  let L := D ⊓ X
  have l : L ≤ D := inf_le_left
  have yi (i : Fin r) : D ≤ Y i := hd ▸ iInf_le Y i
  have li (i : Fin r) : L ≤ H i := le_inf inf_le_right (l.trans (yi i))
  let g : L →ₗ[K] (∀ i, H i) := LinearMap.pi (fun i => inclusion (li i))
  have gi : Function.Injective g := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : H ⟨0,hr⟩ => (z:V)) (congrFun h ⟨0,hr⟩))
  have w : finrank K (∀ i, H i) = r * (finrank K X - finrank K X') := by
    rw [finrank_pi_fintype]
    simp [H,relative_dimension hx (hy _)]
  rw [← w] at cap
  obtain ⟨u,k,p⟩ := map_with_kernel he l (dis.mono_right inf_le_right) cap g gi
  have step (i : Fin r) : ∃ f : V →ₗ[K] (H i),
      (∀ x : D, f x = u x i) ∧ (∀ x : H i, f x = x) := by
    apply glue ((LinearMap.proj i).comp u) LinearMap.id
    intro x y xy
    let z : L := ⟨x,x.property,show (x:V) ∈ X from xy.symm ▸ y.property.1⟩
    change u (inclusion l z) i = y
    rw [p]
    exact Subtype.ext xy
  choose f hf hfix using step
  refine ⟨fun i => Y i ⊓ LinearMap.ker (f i),fun _ => inf_le_left,?_,?_⟩
  · intro i
    have a : X ⊔ Y i = ⊤ := by
      apply top_unique
      rw [← (hy i).sup_eq_top]
      exact sup_le_sup hx le_rfl
    exact kernel_compl a (f i) (hfix i)
  · apply le_antisymm
    · intro x hx'
      have all := (mem_iInf _).mp hx'
      have dx : x ∈ D := by
        rw [← hd]
        exact (mem_iInf _).mpr (fun i => (all i).1)
      apply (k ⟨x,dx⟩).mp
      funext i
      exact (hf i ⟨x,dx⟩).symm.trans (LinearMap.mem_ker.mp (all i).2)
    · intro x ex
      have dx := he ex
      have t := (k ⟨x,dx⟩).mpr ex
      exact (mem_iInf _).mpr (fun i =>
        ⟨yi i dx,LinearMap.mem_ker.mpr ((hf i ⟨x,dx⟩).trans (congrFun t i))⟩)

end Opposite
