module

public import SmithLayers.LiftCharacter

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {E F : Lattice M} {G H : Lattice N}
/-- Both adjoints to the full character groups are bijections. -/
structure Perfect (M N : Type) [AddCommGroup M] [AddCommGroup N] where
  form : M →+ Char N
  left : Function.Bijective form
  right : Function.Bijective form.flip

theorem bijective_of_surjective (b : M →+ Char N) (l : Function.Surjective b)
    (r : Function.Surjective b.flip) : Function.Bijective b := by
  refine ⟨fun x y h => sub_eq_zero.mp (CharacterModule.eq_zero_of_character_apply ?_),l⟩
  intro c
  obtain ⟨z,e⟩ := r (show Char M from c)
  change (show Char M from c) (x-y) = 0
  rw [←e,map_sub]
  exact sub_eq_zero.mpr (congrArg (fun f : Char N => f z) h)

def transport (b : Perfect M N) {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ M) (f : Y ≃+ N) : Perfect X Y := by
  let a := AddMonoidHom.mk' (fun x : X => (b.form (e x)).comp f.toAddMonoidHom)
    (by intro x y; ext z; simp)
  have l : Function.Surjective a := by
    intro c
    obtain ⟨x,h⟩ := b.left.2 (c.comp f.symm.toAddMonoidHom)
    refine ⟨e.symm x,?_⟩
    ext z
    change b.form (e (e.symm x)) (f z) = c z
    rw [e.apply_symm_apply,h,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,f.symm_apply_apply]
  have r : Function.Surjective a.flip := by
    intro c
    obtain ⟨y,h⟩ := b.right.2 (c.comp e.symm.toAddMonoidHom)
    refine ⟨f.symm y,?_⟩
    ext z
    change b.form.flip (f (f.symm y)) (e z) = c z
    rw [f.apply_symm_apply,h,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,e.symm_apply_apply]
  exact ⟨a,bijective_of_surjective a l r,bijective_of_surjective a.flip r l⟩

variable [Module.Finite ℤ M] [Module.Free ℤ M]

def dual_pair (u : Pure E) (v : Pure F) :
    Perfect (Defect E F) (Tor ((Dual ℤ M) ⧸ (E.dualAnnihilator ⊔ F.dualAnnihilator))) := by
  let a := (paired u v).link
  have l : Function.Surjective a := by
    intro c
    obtain ⟨x,h⟩ := (paired u v).flip.realizes (pure_ann F) (pure_ann E) c
    exact ⟨x,AddMonoidHom.ext fun y => ((paired u v).pairing_flip x y).trans (h y)⟩
  have r : Function.Surjective a.flip := by
    intro c
    obtain ⟨x,h⟩ := (paired u v).realizes u v c
    exact ⟨x,AddMonoidHom.ext h⟩
  have h : E.dualAnnihilator ⊔ F.dualAnnihilator = F.dualAnnihilator ⊔ E.dualAnnihilator :=
    sup_comm _ _
  rw [h]
  exact ⟨a,bijective_of_surjective a l r,bijective_of_surjective a.flip r l⟩

end SmithLayers.Duality
