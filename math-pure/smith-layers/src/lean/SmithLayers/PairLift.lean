module

public import SmithLayers.DirectSummands

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {E F : Lattice M} {G H : Lattice N}
abbrev QZ := AddCircle (1 : ℚ)
abbrev Defect (E F : Lattice M) := Tor (M ⧸ (E ⊔ F))
abbrev Char (M : Type) [AddCommGroup M] := M →+ QZ

def residue : ℚ →+ QZ := QuotientAddGroup.mk' (AddSubgroup.zmultiples 1)

theorem residue_zero (x : ℚ) : residue x = 0 ↔ ∃ n : ℤ, (n : ℚ) = x := by
  change (x : QZ) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

def project (U : Lattice M) : hull U →+ Tor (M ⧸ U) :=
  (U.mkQ.toAddMonoidHom.comp (hull U).subtype.toAddMonoidHom).codRestrict _
    (fun x => x.property)

theorem project_zero {U : Lattice M} (x : hull U) :
    project U x = 0 ↔ x.val ∈ U := by
  rw [← Subtype.val_inj]
  exact Submodule.Quotient.mk_eq_zero U

theorem project_onto (U : Lattice M) : Function.Surjective (project U) := by
  intro t
  obtain ⟨x,e⟩ := U.mkQ_surjective t.val
  have h : U.mkQ x ∈ AddCommGroup.torsion _ := e.symm ▸ t.property
  exact ⟨⟨x,h⟩,Subtype.ext e⟩

structure Lift (E F : Lattice M) (t : Defect E F) where
  x : M
  rep : (E ⊔ F).mkQ x = t.val
  n : ℤ
  nz : n ≠ 0
  a : M
  ha : a ∈ E
  b : M
  hb : b ∈ F
  eq : a+b = n • x

def lift (t : Defect E F) : Lift E F t := Classical.choice (by
  obtain ⟨x,rfl⟩ := project_onto (E ⊔ F) t
  obtain ⟨n,h,l⟩ := (hull_iff _ _).mp x.property
  obtain ⟨a,s,b,v,e⟩ := Submodule.mem_sup.mp l
  exact ⟨⟨x.val,rfl,n,h,a,s,b,v,e⟩⟩)

/-- G is the annihilator of F, H the annihilator of E. Reversing the order
    makes the divided evaluation symmetric under interchange of lattices. -/
structure Paired (E F : Lattice M) (G H : Lattice N) where
  ev : N ≃ₗ[ℤ] Dual ℤ M
  rev : M ≃ₗ[ℤ] Dual ℤ N
  co : ∀ y x, ev y x = rev x y
  e : ∀ x, x ∈ E ↔ ∀ y ∈ H, ev y x = 0
  f : ∀ x, x ∈ F ↔ ∀ y ∈ G, ev y x = 0
  g : ∀ y, y ∈ G ↔ ∀ x ∈ F, ev y x = 0
  h : ∀ y, y ∈ H ↔ ∀ x ∈ E, ev y x = 0

def Paired.flip (p : Paired E F G H) : Paired G H E F :=
  ⟨p.rev,p.ev,fun x y => (p.co y x).symm,
    fun y => by simp only [←p.co];exact p.g y,
    fun y => by simp only [←p.co];exact p.h y,
    fun x => by simp only [←p.co];exact p.e x,
    fun x => by simp only [←p.co];exact p.f x⟩

def paired [Module.Finite ℤ M] [Module.Free ℤ M] (a : Pure E) (b : Pure F) :
    Paired E F F.dualAnnihilator E.dualAnnihilator :=
  ⟨LinearEquiv.refl ℤ _,evalEquiv ℤ M,fun _ _ => rfl, polar a,polar b,
    fun y => Submodule.mem_dualAnnihilator y,fun y => Submodule.mem_dualAnnihilator y⟩

end SmithLayers.Duality
