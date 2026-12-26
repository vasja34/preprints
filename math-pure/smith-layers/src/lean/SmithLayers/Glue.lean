module

public import SmithLayers.Perfect

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {E F : Lattice M} {G H : Lattice N}
theorem glue {f : Dual ℤ M} (h : f ∈ (E ⊓ F).dualAnnihilator) :
    ∃ l : Dual ℤ ↥(E ⊔ F), ∀ a ∈ E, ∀ b ∈ F, ∀ x : ↥(E ⊔ F), a + b = x.val → l x = f a := by
  have pick (x : ↥(E ⊔ F)) : ∃ a : M, a ∈ E ∧ x.val - a ∈ F := by
    obtain ⟨a,p,b,q,e⟩ := Submodule.mem_sup.mp x.property
    exact ⟨a,p,by rw [←e,add_sub_cancel_left];exact q⟩
  choose a m r using pick
  have agree (z) (p : z ∈ E) (x : ↥(E ⊔ F)) (q : x.val - z ∈ F) : f (a x) = f z := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (Submodule.mem_dualAnnihilator _).mp h
    refine ⟨E.sub_mem (m x) p,?_⟩
    have b := F.sub_mem q (r x)
    rwa [sub_sub_sub_cancel_left] at b
  have v (x y : ↥(E ⊔ F)) : f (a (x+y)) = f (a x) + f (a y) := by
    rw [←map_add]
    refine agree _ (E.add_mem (m x) (m y)) _ ?_
    rw [Submodule.coe_add,add_sub_add_comm]
    exact F.add_mem (r x) (r y)
  refine ⟨(AddMonoidHom.mk' (fun x => f (a x)) v).toIntLinearMap,fun z p b q x e => ?_⟩
  exact agree z p x (by rw [←e,add_sub_cancel_left];exact q)

theorem ann_sum [Module.Finite ℤ M] (s : Pure (E ⊔ F)) :
    (E ⊓ F).dualAnnihilator = E.dualAnnihilator ⊔ F.dualAnnihilator := by
  refine le_antisymm ?_ (Submodule.sup_dualAnnihilator_le_inf _ _)
  intro f h
  obtain ⟨l,m⟩ := glue h
  obtain ⟨g,e⟩ := extend s l
  have r (a) (p : a ∈ E) (b) (q : b ∈ F) : g (a+b) = f a := by
    let x : ↥(E ⊔ F) := ⟨a+b,Submodule.mem_sup.mpr ⟨a,p,b,q,rfl⟩⟩
    exact (e x).trans (m a p b q x rfl)
  refine Submodule.mem_sup.mpr ⟨f-g,?_,g,?_,sub_add_cancel _ _⟩
  · refine (Submodule.mem_dualAnnihilator _).mpr fun x t => ?_
    rw [LinearMap.sub_apply,sub_eq_zero]
    simpa using (r x t 0 F.zero_mem).symm
  refine (Submodule.mem_dualAnnihilator _).mpr fun x t => ?_
  simpa using r 0 E.zero_mem x t

end SmithLayers.Duality
