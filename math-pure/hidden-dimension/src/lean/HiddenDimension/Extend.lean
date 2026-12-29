module

public import HiddenDimension.Geometry
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearPMap

@[expose] public section

/- Two elementary extension facts for a prescribed common kernel. -/
namespace Opposite
open Module Submodule
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem glue {D H : Submodule K V} (f : D →ₗ[K] W) (g : H →ₗ[K] W)
    (e : ∀ (x : D) (y : H), (x : V) = y → f x = g y) :
    ∃ t : V →ₗ[K] W, (∀ x : D, t x = f x) ∧ (∀ x : H, t x = g x) := by
  let p : V →ₗ.[K] W := ⟨D,f⟩
  let q : V →ₗ.[K] W := ⟨H,g⟩
  let s := p.sup q e
  obtain ⟨t,ht⟩ := s.toFun.exists_extend
  refine ⟨t, fun x => ?_, fun x => ?_⟩
  · let z : s.domain := ⟨x,(p.left_le_sup q e).1 x.property⟩
    exact (LinearMap.congr_fun ht z).trans (@(p.left_le_sup q e).2 x z rfl).symm
  · let z : s.domain := ⟨x,(p.right_le_sup q e).1 x.property⟩
    exact (LinearMap.congr_fun ht z).trans (@(p.right_le_sup q e).2 x z rfl).symm

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem match_embeddings {U : Type*} [AddCommGroup U] [Module K U]
    (f g : U →ₗ[K] W) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ a : W ≃ₗ[K] W, ∀ u, a (f u) = g u := by
  let f' := LinearEquiv.ofInjective f hf
  let g' := LinearEquiv.ofInjective g hg
  obtain ⟨a,h⟩ := Submodule.exists_linearEquiv_restrict_eq (f'.symm.trans g')
  refine ⟨a,fun u => ?_⟩
  have E := h (f' u)
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at E
  exact E.symm

theorem map_with_kernel {D E H : Submodule K V}
    (he : E ≤ D) (hh : H ≤ D) (dis : Disjoint E H)
    (cap : finrank K D ≤ finrank K E + finrank K W)
    (g : H →ₗ[K] W) (hg : Function.Injective g) :
    ∃ t : D →ₗ[K] W, (∀ x : D, t x = 0 ↔ (x:V) ∈ E) ∧
      ∀ x : H, t (inclusion hh x) = g x := by
  let L := E.comap D.subtype
  have e : L.map D.subtype = E := by
    rw [show L = E.comap D.subtype from rfl, map_comap_eq, range_subtype, inf_eq_right.mpr he]
  have l : finrank K L = finrank K E := by
    rw [(D.equivSubtypeMap L).finrank_eq,e]
  have low : finrank K (D ⧸ L) ≤ finrank K W := by
    have h := L.finrank_quotient_add_finrank
    omega
  obtain ⟨f,inj⟩ := finrank_le_iff_exists_linearMap.mp low
  let u := f.comp L.mkQ
  have k (x : D) : u x = 0 ↔ (x:V) ∈ E := by
    change f (L.mkQ x) = 0 ↔ _
    rw [map_eq_zero_iff f inj, mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have ei : Function.Injective (u.comp (inclusion hh)) := by
    intro a b ab
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Submodule.disjoint_def.mp dis
    · exact (k (inclusion hh (a-b))).mp (by rw [map_sub, map_sub]; exact sub_eq_zero.mpr ab)
    · exact (a-b).property
  obtain ⟨a,ha⟩ := match_embeddings (u.comp (inclusion hh)) g ei hg
  exact ⟨a.toLinearMap.comp u, fun x => (map_eq_zero_iff a a.injective).trans (k x),ha⟩

end Opposite
