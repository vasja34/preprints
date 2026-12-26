module

public import SmithLayers.Delay

@[expose] public section

noncomputable section
namespace SmithLayers.Local

open IsLocalRing
open scoped Pointwise

variable {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [AddCommGroup M] [Module R M] {π : R} (u : Irreducible π)
  {I J : Type} [Fintype I] [Fintype J]


def line (a : R) : Submodule R (Bool → R) where
  carrier := {x | x true = a * x false}
  add_mem' := by
    change ∀ {x y : Bool → R}, x true = a * x false → y true = a * y false →
      x true + y true = a * (x false + y false)
    intro x y h g
    rw [h,g,mul_add]
  zero_mem' := (mul_zero a).symm
  smul_mem' := by
    intro t x e
    change x true = a * x false at e
    change t * x true = a * (t * x false)
    rw [e,mul_left_comm]

def lineIso (a : R) : line a ≃ₗ[R] R where
  toFun x := x.val false
  invFun t := ⟨fun b => if b then a*t else t,rfl⟩
  left_inv x := by
    ext b
    cases b
    · rfl
    exact Eq.symm (show x.val true = a * x.val false from x.property)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include u
omit [IsDiscreteValuationRing R] in
theorem pure_line (a : R) : lift π (line a) = line a := by
  ext x
  change π * x true = a * (π * x false) ↔ x true = a * x false
  rw [mul_left_comm a π,mul_right_inj' u.ne_zero]

theorem one_line (a : R) :
    Module.finrank (ResidueField R) (red (line a)) = 1 := by
  rw [stable_rank u _ (pure_line u a),(lineIso a).finrank_eq,Module.finrank_self]

theorem independent :
    (meter u Bool).rank (line 0) = 1 ∧ (meter u Bool).rank (line 1) = 1 ∧
    (meter u Bool).rank (line 0 ⊔ line 0) = 1 ∧
    (meter u Bool).rank (line 0 ⊔ line 1) = 2 := by
  have e : line (0:R) ⊔ line 1 = ⊤ := by
    apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨fun b => if b then 0 else x false - x true,
      (zero_mul _).symm, fun _ => x true,(one_mul _).symm,?_⟩
    funext b
    cases b <;> simp
  rw [sup_idem,e]
  refine ⟨one_line u 0,one_line u 1,one_line u 0,?_⟩
  simpa only [Meter.readAt,Function.iterate_zero_apply,start,nonpos_iff_eq_zero,
    ↓reduceIte,Fintype.card_bool] using visible (I:=Bool) u 0 0

omit [IsDiscreteValuationRing R] in
theorem strict_growth :
    let v : Bool → R := fun b => if b then 1 else 0
    v ∈ lift π (line 0 ⊔ line π) ∧ v ∉ (lift π (line 0) ⊔ lift π (line π)) := by
  intro v
  rw [pure_line u,pure_line u]
  constructor
  · change π • v ∈ line 0 ⊔ line π
    refine Submodule.mem_sup.mpr ⟨fun b => if b then 0 else -1,
      (zero_mul _).symm,fun b => if b then π else 1,(mul_one _).symm,?_⟩
    funext b
    cases b <;> simp [v]
  intro h
  obtain ⟨x,hx,y,hy,g⟩ := Submodule.mem_sup.mp h
  change x true = 0 * x false at hx
  change y true = π * y false at hy
  have a : x true + y true = 1 := congrFun g true
  rw [hx,zero_mul,zero_add,hy] at a
  exact u.not_isUnit (isUnit_of_dvd_one ⟨_,a.symm⟩)

end SmithLayers.Local
