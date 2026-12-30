import SplitArithmetic.Layers

/-! A sum along a diagonal propagates a correction and cancels all
interior commutators. -/
namespace SplitArithmetic.Flag
open Module
variable {V W A : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup A] [Module ℚ A] {B : End ℚ V} {q : V →ₗ[ℚ] W}

def ladder (B F : End ℚ V) : ℕ → End ℚ V
  | 0 => F
  | s+1 => F*B^(s+1) + B*ladder B F s

theorem telescope (B F : End ℚ V) (s : ℕ) :
    ladder B F s*B + B^(s+1)*F = F*B^(s+1)+B*ladder B F s := by
  induction s with
  | zero => simp [ladder]
  | succ s ih =>
    have e := congrArg (B * ·) ih
    rw [mul_add,mul_add,← mul_assoc B (ladder _ _ _), ← mul_assoc B (B^(s+1)),
      ← pow_succ'] at e
    rw [ladder,add_mul,add_assoc,e,mul_add,mul_assoc F (B^(s+1)) B,
      ← pow_succ,add_assoc]

theorem ladder_action (u : QuotientData B q) (F : End ℚ V) (s : ℕ) (x : V) :
    q (ladder B F s x) = q (F ((B^s) x)) := by
  cases s with
  | zero => rw [ladder,pow_zero];rfl
  | succ s =>
    rw [ladder,LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_add,killed u,add_zero]

theorem factor (f : V →ₗ[ℚ] A) (g : V →ₗ[ℚ] W) (k : f.ker ≤ g.ker) :
    ∃ y : A →ₗ[ℚ] W, ∀ x, y (f x) = g x := by
  let h := f.ker.liftQ g k ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨y,u⟩ := h.exists_extend
  refine ⟨y,fun x => ?_⟩
  change (y ∘ₗ f.range.subtype) (f.rangeRestrict x) = _
  rw [u]
  dsimp only [h,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [show f.rangeRestrict x = f.quotKerEquivRange (Submodule.Quotient.mk x) from rfl,
    LinearEquiv.symm_apply_apply]
  rfl

theorem section_at (B : End ℚ V) (q : V →ₗ[ℚ] W) (s : ℕ) :
    ∃ f : layer B q s →ₗ[ℚ] (B^s).ker, ∀ x, q (f x).val = x.val := by
  let g : (B^s).ker →ₗ[ℚ] layer B q s :=
    (q ∘ₗ (B^s).ker.subtype).codRestrict _ fun x => ⟨x.val,x.property,rfl⟩
  have e : Function.Surjective g := by
    rintro ⟨_,v,z,rfl⟩
    exact ⟨⟨v,z⟩,rfl⟩
  obtain ⟨f,h⟩ := Module.projective_lifting_property g LinearMap.id e
  exact ⟨f,fun x => congrArg Subtype.val (LinearMap.congr_fun h x)⟩

end SplitArithmetic.Flag
