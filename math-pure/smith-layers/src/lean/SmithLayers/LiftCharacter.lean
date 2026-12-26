module

public import SmithLayers.Divided

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {E F : Lattice M} {G H : Lattice N}
variable [Module.Finite ℤ M]

theorem integer_on (u : Pure E) (g : M →ₗ[ℤ] ℚ) (v : ∀ x ∈ E, residue (g x) = 0) :
    ∃ h : Dual ℤ M, ∀ x ∈ E, (h x : ℚ) = g x := by
  choose f hf using fun x : E => (residue_zero _).mp (v x.val x.property)
  have a (x y : E) : f (x+y) = f x + f y := by
    apply Int.cast_injective (α:=ℚ)
    rw [hf,Int.cast_add,hf,hf]
    exact map_add g _ _
  obtain ⟨h,w⟩ := extend u (AddMonoidHom.mk' f a).toIntLinearMap
  refine ⟨h,fun x m => ?_⟩
  rw [show h x = f ⟨x,m⟩ from w ⟨x,m⟩]
  exact hf ⟨x,m⟩

variable [Module.Free ℤ M]

theorem rational_lift (U : Lattice M) (χ : Char (Tor (M ⧸ U))) :
    ∃ g : M →ₗ[ℤ] ℚ, ∀ x : hull U, residue (g x.val) = χ (project U x) := by
  have h : Function.Surjective (residue.toIntLinearMap) :=
    QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples 1)
  obtain ⟨g,e⟩ := projective_lifting_property _ (χ.comp (project U)).toIntLinearMap h
  obtain ⟨f,p⟩ := extend (pure_hull U) g
  exact ⟨f,fun x => by rw [p];exact LinearMap.congr_fun e x⟩

theorem normalized_lift (u : Pure E) (v : Pure F) (χ : Char (Defect E F)) :
    ∃ (g : M →ₗ[ℤ] ℚ) (l : Dual ℤ M), (∀ x : hull (E ⊔ F),
      residue (g x.val) = χ (project _ x)) ∧
      (∀ x ∈ E, (l x : ℚ) = g x) ∧ (∀ x ∈ F, g x = 0) := by
  obtain ⟨f,h⟩ := rational_lift (E ⊔ F) χ
  have z (x) (m : x ∈ E ⊔ F) : residue (f x) = 0 := by
    let y : hull (E ⊔ F) := ⟨x,hull_le _ m⟩
    exact (h y).trans (by rw [(project_zero y).mpr m,map_zero])
  obtain ⟨b,k⟩ := integer_on v f (fun x m => z x (Submodule.mem_sup_right m))
  let g := f - ((Int.castAddHom ℚ).toIntLinearMap.comp b)
  have a (x) : residue (g x) = residue (f x) := by
    change residue (f x - (b x : ℚ)) = _
    rw [map_sub,(residue_zero _).mpr ⟨b x,rfl⟩,sub_zero]
  obtain ⟨l,d⟩ := integer_on u g (fun x m => (a x).trans (z x (Submodule.mem_sup_left m)))
  refine ⟨g,l,fun x => (a x.val).trans (h x),d,fun x m => ?_⟩
  exact sub_eq_zero.mpr (k x m).symm

namespace Paired

variable [Module.Finite ℤ N] (p : Paired E F G H)

omit [Module.Finite ℤ M] [Module.Free ℤ M] in
theorem compatible {y : N} (h : ∀ x ∈ E, x ∈ F → p.ev y x = 0) :
    y ∈ hull (G ⊔ H) := by
  apply (hull_test _ _).mpr
  intro l hl
  obtain ⟨x,rfl⟩ := p.rev.surjective l
  have t := (Submodule.mem_dualAnnihilator _).mp hl
  rw [←p.co]
  exact h x ((p.e _).mpr fun z m => (p.co z _).trans (t z (Submodule.mem_sup_right m)))
    ((p.f _).mpr fun z m => (p.co z _).trans (t z (Submodule.mem_sup_left m)))

theorem realizes (u : Pure E) (v : Pure F) (χ : Char (Defect E F)) :
    ∃ t : Defect G H, ∀ s, p.pairing s t = χ s := by
  obtain ⟨g,l,q,d,z⟩ := normalized_lift u v χ
  obtain ⟨y,rfl⟩ := p.ev.surjective l
  have h : y ∈ hull (G ⊔ H) := p.compatible fun x a b =>
    Int.cast_injective (α:=ℚ) ((d x a).trans ((z x b).trans Int.cast_zero.symm))
  refine ⟨project _ ⟨y,h⟩,fun s => ?_⟩
  let x := lift s
  rw [p.eval_lifts x (y:=y) rfl]
  have m : x.x ∈ hull (E ⊔ F) :=
    (hull_iff _ _).mpr ⟨x.n,x.nz,Submodule.mem_sup.mpr ⟨_,x.ha,_,x.hb,x.eq⟩⟩
  have a : (p.ev y x.a : ℚ) = x.n * g x.x := by
    rw [d x.a x.ha,←add_zero (g x.a),← z x.b x.hb,←map_add,x.eq,map_smul,zsmul_eq_mul]
  have b : project (E ⊔ F) ⟨x.x,m⟩ = s := Subtype.ext x.rep
  exact (show p.frac x y = residue (g x.x) from by
    rw [frac,a,mul_comm,mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr x.nz)]).trans
      ((q ⟨x.x,m⟩).trans (congrArg χ b))

end Paired

end SmithLayers.Duality
