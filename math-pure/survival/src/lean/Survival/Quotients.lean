module

public import Survival.Ranks

@[expose] public section
noncomputable section
namespace Survival

section
variable {R X Y Z : Type*} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
variable (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)

/-- The induced map from the second cokernel to the quotient by the old image. -/
def comparison : (Y ⧸ f.range) →ₗ[R] (Z ⧸ (g.comp f).range) :=
  f.range.liftQ ((g.comp f).range.mkQ.comp g) (by
    rintro _ ⟨x, rfl⟩
    exact (LinearMap.mem_ker).mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩))

theorem comparison_at (y : Y) :
    comparison f g (f.range.mkQ y) = (g.comp f).range.mkQ (g y) := rfl

theorem image_nested : (g.comp f).range ≤ g.range := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x,rfl⟩

theorem comparison_image :
    (comparison f g).range = g.range.map (g.comp f).range.mkQ := by
  ext w
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective q
    exact ⟨g y, ⟨y,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y,rfl⟩, rfl⟩
    exact ⟨f.range.mkQ y, rfl⟩

theorem comparison_zero (y : Y) :
    comparison f g (f.range.mkQ y) = 0 ↔ g y ∈ (g.comp f).range := by
  rw [comparison_at]
  exact Submodule.Quotient.mk_eq_zero _

theorem comparison_kernel :
    (comparison f g).ker = g.ker.map f.range.mkQ := by
  ext w
  obtain ⟨y,rfl⟩ := f.range.mkQ_surjective w
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (comparison_zero f g y).mp (LinearMap.mem_ker.mp h)
    refine ⟨y - f x, ?_, ?_⟩
    · change y - f x ∈ g.ker
      rw [LinearMap.mem_ker,map_sub]
      exact sub_eq_zero.mpr hx.symm
    · rw [map_sub,show f.range.mkQ (f x) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,sub_zero]
  · rintro ⟨u, hu, h⟩
    rw [LinearMap.mem_ker,← h,comparison_at,LinearMap.mem_ker.mp hu,map_zero]
end

theorem layer_kernel {a b kernel cokernel : ℝ}
    (first : a = b + kernel) (second : a = cokernel + b) :
    kernel = cokernel := by linarith

theorem old_layer (m e m' e' : ℝ) :
    (m-e)-(m'-e') = (m-m') - (e-e') := by ring

theorem quotient_lengths {e v c d k b : ℝ}
    (middle : c = v + k) (last : e = v+d)
    (hk : 0 ≤ k) (small : k ≤ b) :
    0 ≤ c-v ∧ c-v ≤ b ∧ e-v = d := by
  constructor
  · linarith
  constructor <;> linarith


end Survival
