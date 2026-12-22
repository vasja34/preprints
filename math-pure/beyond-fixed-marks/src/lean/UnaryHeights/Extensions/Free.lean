module

public import UnaryHeights.Extensions.Own

@[expose] public section

noncomputable section
namespace LocalExtensions
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore
open scoped ENNReal NNReal
set_option maxHeartbeats 1400000
open MinimalSystems
namespace Free
variable (A : ArithmeticGaussianGeometry) (w : Weights) (p q : Nat.Primes)

abbrev aug :=
  let M := Bound.pre (place A p)
  Side.extend M M (w p)

def atlas : Atlas A :=
  ⟨fun l => (aug A w l).choose,
   fun l => Bound.frame (Classical.choice (aug A w l).choose_spec.1)⟩

abbrev variant (w : Weights) := Modify.reduced Ω (atlas Ω w)

theorem scalar_law :
    ker (place (variant w) p).toMeasuredSubmoduleSystem q = 0 ∧
    defect (place (variant w) p).toMeasuredSubmoduleSystem p = 1 + w p ∧
    (p ≠ q → defect (place (variant w) p).toMeasuredSubmoduleSystem q = 0) := by
  let M := Bound.pre (place Ω p)
  have h : (place Ω p).SubmoduleSystemSubCondition p.val := Ω.subgroup_equiv_prod p
  have a := Modify.reads Ω (atlas Ω w) p q
  have b := Modify.reads Ω (atlas Ω w) p p
  have e := (aug Ω w p).choose_spec.2 q
  have d := (aug Ω w p).choose_spec.2 p
  refine ⟨a.1.trans (e.1.trans ?_),b.2.trans (d.2.trans ?_),fun ne => a.2.trans (e.2.trans ?_)⟩
  · rw [Bound.no_pre_kernel h q,mul_zero,add_zero]
  · rw [Bound.pre_defect Ω p,mul_one]
  · have z : defect M q = 0 := M.rel_eq_zero_of_le (Bound.unit_on_pre h ne).2.ge
    rw [z,mul_zero,add_zero]

theorem minimal : Minimal (variant w) := Modify.minimal Ω (atlas Ω w) realized.1
theorem arithmetic : Result (variant w) := MinimalSystems.complete (minimal w)

theorem determines {u v : Weights} {g} (h : Embeds (variant u) (variant v) g) : u = v := by
  funext l
  have a := (prices (g.2 l) (place (variant u) l).rel (place (variant v) l).rel (h.2 l).2.1 l).2
  have e : defect (place (variant v) l).toMeasuredSubmoduleSystem l = defect (place (variant u) l).toMeasuredSubmoduleSystem l := a
  rw [(scalar_law v l l).2.1,(scalar_law u l l).2.1] at e
  exact ENNReal.coe_injective ((ENNReal.add_right_inj ENNReal.one_ne_top).mp e.symm)

theorem classified {u v : Weights} : (∃! g, Embeds (variant u) (variant v) g) ↔ u = v := by
  constructor
  · rintro ⟨g,h,_⟩
    exact determines h
  · rintro rfl
    exact (local_to_global (minimal u) (minimal u).1.2.1).mp
      (fun l => ⟨_,identity _ l,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩)

end Free
end LocalExtensions
