module

public import SmithLayers.Glue

@[expose] public section

noncomputable section
namespace SmithLayers.Duality

open SmithLayers.Integral Module
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
variable {E F : Lattice M} {G H : Lattice N}
abbrev Between (U V : Lattice M) := ↥U ⧸ (V.comap U.subtype)

def includeBetween (U V : Lattice M) : Between U V →ₗ[ℤ] M ⧸ V :=
  (V.comap U.subtype).mapQ V U.subtype le_rfl

theorem include_injective (U V : Lattice M) : Function.Injective (includeBetween U V) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (V.comap U.subtype).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (V.comap U.subtype).mkQ_surjective y
  exact (Submodule.Quotient.eq _).mpr ((Submodule.Quotient.eq V).mp
    (show V.mkQ x.val = V.mkQ y.val from h))

def between_equiv {U V : Lattice M} (h : V ≤ U) (p : Pure U) :
    Tor (Between U V) ≃+ Tor (M ⧸ V) := by
  let j := (includeBetween U V).toAddMonoidHom
  let i : Tor (Between U V) →+ Tor (M ⧸ V) :=
    (j.comp (AddCommGroup.torsion _).subtype).codRestrict _
      (fun x => torsion_map j x.property)
  refine AddEquiv.ofBijective i ⟨fun _ _ e => Subtype.ext
    (include_injective U V (congrArg Subtype.val e)),fun q => ?_⟩
  obtain ⟨x,rfl⟩ := project_onto V q
  obtain ⟨n,nz,b⟩ := (hull_iff _ _).mp x.property
  let y : U := ⟨x.val,p ((hull_iff U _).mpr ⟨n,nz,h b⟩)⟩
  let W := V.comap U.subtype
  have r : y ∈ hull W := (hull_iff W y).mpr ⟨n,nz,b⟩
  exact ⟨project W ⟨y,r⟩,rfl⟩

abbrev Triple (A B C : Lattice M) := Between (A ⊓ (B ⊔ C)) ((A ⊓ B) ⊔ (A ⊓ C))
abbrev Total (A B C : Lattice M) := M ⧸ (A ⊔ B ⊔ C)

theorem dist_le (A B C : Lattice M) :
    (A ⊓ B) ⊔ (A ⊓ C) ≤ A ⊓ (B ⊔ C) :=
  sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)

variable [Module.Finite ℤ M] [Module.Free ℤ M] {A B C : Lattice M}

/-- The torsion in the defect of three saturated subgroups pairs perfectly
    with the torsion in the quotient by the sum of their integral annihilators. -/
def duality (a : Pure A) (b : Pure B) (c : Pure C)
    (ab : Pure (A ⊔ B)) (ac : Pure (A ⊔ C)) (bc : Pure (B ⊔ C)) :
    Perfect (Tor (Triple A B C))
      (Tor (Total A.dualAnnihilator B.dualAnnihilator C.dualAnnihilator)) := by
  have e := dual_pair (pure_inf a b) (pure_inf a c)
  rw [ann_sum ab,ann_sum ac,←sup_assoc,sup_eq_left.mpr (show A.dualAnnihilator ≤
    A.dualAnnihilator ⊔ B.dualAnnihilator from le_sup_left)] at e
  exact transport e (between_equiv (dist_le A B C) (pure_inf a bc)) (AddEquiv.refl _)

theorem bidual {U : Lattice M} (h : Pure U) :
    Submodule.map (evalEquiv ℤ M).toLinearMap U = U.dualAnnihilator.dualAnnihilator := by
  ext x
  obtain ⟨x,rfl⟩ := (evalEquiv ℤ M).surjective x
  rw [Submodule.mem_map_equiv,(evalEquiv ℤ M).symm_apply_apply,polar h,Submodule.mem_dualAnnihilator]
  rfl

def recover (a : Pure A) (b : Pure B) (c : Pure C)
    (ab : Pure (A ⊔ B)) (ac : Pure (A ⊔ C)) (bc : Pure (B ⊔ C)) :
    Perfect (Tor (Triple A.dualAnnihilator B.dualAnnihilator C.dualAnnihilator))
      (Tor (Total A B C)) := by
  have d := duality (pure_ann A) (pure_ann B) (pure_ann C)
    (by rw [←ann_sum ab];exact pure_ann _) (by rw [←ann_sum ac];exact pure_ann _)
    (by rw [←ann_sum bc];exact pure_ann _)
  refine transport d (AddEquiv.refl _) (tor_congr (Submodule.Quotient.equiv _ _
    (evalEquiv ℤ M) ?_).toAddEquiv)
  rw [Submodule.map_sup,Submodule.map_sup,bidual a,bidual b,bidual c]

theorem free_defect (h : Disjoint A B) (k : Disjoint A C) :
    Module.Free ℤ (Triple A B C) := by
  unfold Triple
  rw [h.eq_bot,k.eq_bot,sup_bot_eq]
  have v : (⊥ : Lattice M).comap (A ⊓ (B ⊔ C)).subtype = ⊥ := by
    rw [←LinearMap.ker,Submodule.ker_subtype]
  unfold Between
  rw [v]
  let := pure_quotient (U:=(⊥ : Lattice ↥(A ⊓ (B ⊔ C)))) (by
    intro x u
    obtain ⟨n,nz,p⟩ := (hull_iff _ _).mp u
    exact (isTorsionFree_iff_smul_eq_zero.mp inferInstance n x
      (show n • x = 0 from p)).resolve_left nz)
  infer_instance

end SmithLayers.Duality
