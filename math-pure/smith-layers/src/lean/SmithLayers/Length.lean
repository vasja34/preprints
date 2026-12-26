module

public import SmithLayers.Depth
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

noncomputable section
namespace SmithLayers.Local

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Image of X in the quotient by Y, with composition length over R. -/
def rel (X Y : Submodule R M) : ℕ∞ := Module.length R (X.map Y.mkQ)

theorem quotient (X : Submodule R M) (f : M →ₗ[R] N) :
    Module.length R (X.map f) = Module.length R (X ⧸ (LinearMap.ker f).comap X.subtype) := by
  have e := (f.comp X.subtype).quotKerEquivRange.length_eq
  rw [LinearMap.ker_comp, LinearMap.range_comp, Submodule.range_subtype] at e
  exact e.symm

theorem ker_test (X : Submodule R M) (f : M →ₗ[R] N) :
    rel X (LinearMap.ker f) = Module.length R (X.map f) := by
  rw [rel,quotient,quotient X f,Submodule.ker_mkQ]

theorem image (X : Submodule R M) (Y : Submodule R N) (f : M →ₗ[R] N) :
    rel (X.map f) Y = rel X (Y.comap f) := by
  unfold rel
  rw [← Submodule.map_comp,quotient,LinearMap.ker_comp,Submodule.ker_mkQ,
    quotient X (Submodule.mkQ _),Submodule.ker_mkQ]

theorem interval (X Y : Submodule R M) :
    Module.length R X = rel X Y + Module.length R ↥(X ⊓ Y) := by
  have e := Module.length_eq_add_of_exact (Y.comap X.subtype).subtype (Y.comap X.subtype).mkQ
    (Submodule.injective_subtype _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have l := (Submodule.equivMapOfInjective X.subtype X.subtype_injective
    (Y.comap X.subtype)).length_eq
  rw [Submodule.map_comap_subtype] at l
  rw [e, l,add_comm,rel,quotient,Submodule.ker_mkQ]

theorem self_zero {X Y : Submodule R M} (e : X ≤ Y) : rel X Y = 0 := by
  have a : X.map Y.mkQ = ⊥ := by
    rw [← le_bot_iff,Submodule.map_le_iff_le_comap,← LinearMap.ker,Submodule.ker_mkQ]
    exact e
  rw [rel,a,Module.length_bot]

theorem strict {X Y : Submodule R M} (a : rel X Y = 0) : X ≤ Y := by
  have c : X.map Y.mkQ = ⊥ := by
    rw [rel,Module.length_eq_zero_iff] at a
    exact Submodule.eq_bot_of_subsingleton
  rwa [← le_bot_iff,Submodule.map_le_iff_le_comap,← LinearMap.ker,Submodule.ker_mkQ] at c

theorem join (X Y : Submodule R M) : rel (X ⊔ Y) Y = rel X Y := by
  rw [rel,Submodule.map_sup,show Y.map Y.mkQ = ⊥ by
    rw [← le_bot_iff,Submodule.map_le_iff_le_comap,← LinearMap.ker,Submodule.ker_mkQ],sup_bot_eq]
  rfl

theorem meet (X Y : Submodule R M) : rel X (X ⊓ Y) = rel X Y := by
  rw [rel,rel,quotient,Submodule.ker_mkQ,Submodule.comap_inf,Submodule.comap_subtype_self,
    top_inf_eq,quotient,Submodule.ker_mkQ]

theorem chain {X Y Z : Submodule R M} (u : Z ≤ Y) (v : Y ≤ X) :
    rel X Z = rel X Y + rel Y Z := by
  have s := interval (X.map Z.mkQ) (Y.map Z.mkQ)
  rw [image,Submodule.comap_map_eq,Submodule.ker_mkQ,sup_eq_left.mpr u,
    inf_eq_right.mpr (Submodule.map_mono v)] at s
  exact s

theorem split (X : Submodule R M) {Y Z : Submodule R M} (a : Z ≤ Y) :
    rel X Z = rel X Y + rel (X ⊓ Y) Z := by
  rw [← meet X Z,chain (inf_le_inf_left X a) inf_le_left,meet]
  congr 1
  rw [← meet (X ⊓ Y) Z,inf_assoc,inf_eq_right.mpr a]

theorem mono {X Y : Submodule R M} (a : X ≤ Y) (Z : Submodule R M) : rel X Z ≤ rel Y Z := by
  rw [rel,rel,Module.length_submodule,Module.length_submodule]
  exact Order.height_mono (Submodule.map_mono a)

theorem anti (X : Submodule R M) {Y Z : Submodule R M} (a : Z ≤ Y) : rel X Y ≤ rel X Z := by
  rw [split X a]
  exact le_add_right le_rfl

theorem thicken (X Y H : Submodule R M) :
    rel ((X ⊔ Y) ⊔ H) (Y ⊔ H) = rel X (Y ⊔ H) := by rw [sup_assoc,join]

theorem directed (X Y H : Submodule R M) :
    rel X (Y ⊔ H) + rel Y H = rel (X ⊔ Y) H := by
  rw [← thicken,← join Y H,← chain le_sup_right (sup_le_sup_right le_sup_right H),join]

end SmithLayers.Local
