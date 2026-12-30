import SplitArithmetic.Discriminants
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! Measure the image of the evaluation map separately from the image
of each individual operator. Both indices concern integral lattices. -/
namespace SplitArithmetic
open Module

def linear (T : Op) : Plane →ₗ[ℤ] Plane where
  toFun := act T
  map_add' := act_add T
  map_smul' := act_scale T

def evaluate (T : Op) (v : Plane) : Op :=
  ⟨v.1, (act T v).1, v.2, (act T v).2⟩

def form (T : Op) (v : Plane) := wedge v (act T v)

noncomputable def indexOf (T : Op) := Nat.card (Plane ⧸ LinearMap.range (linear T))

theorem linear_det (T : Op) : LinearMap.det (linear T) = det T := by
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℤ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, linear, act, det]

theorem is_basis (T : Op) : Function.Bijective (act T) ↔ |det T| = 1 := by
  change Function.Bijective (linear T) ↔ _
  rw [← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, linear_det, Int.isUnit_iff]
  exact abs_eq (by decide : (0:ℤ) ≤ 1) |>.symm

theorem injective_act {T : Op} (h : det T ≠ 0) : Function.Injective (act T) := by
  intro x y g
  have first := act_surfaces T x up
  have second := act_surfaces T right x
  rw [g, act_surfaces] at first second
  have a := mul_left_cancel₀ h first
  have b := mul_left_cancel₀ h second
  simp [wedge, up, right] at a b
  exact Prod.ext a.symm b.symm

theorem image_index {T : Op} (h : det T ≠ 0) : indexOf T = (det T).natAbs := by
  let e := LinearEquiv.ofInjective (linear T) (injective_act h)
  rw [indexOf, ← Submodule.natAbs_det_equiv _ e, ← linear_det]
  rfl

theorem eval_apply (T : Op) (v k : Plane) :
    act (evaluate T v) k = act (mix T k.1 k.2) v := by
  rw [act_mix]
  ext <;> simp [evaluate, act, mul_comm]

theorem eval_det (T : Op) (v : Plane) : det (evaluate T v) = form T v := rfl

theorem eval_test (T : Op) (v : Plane) : reachAll T v ↔ |form T v| = 1 := by
  rw [reachAll, ← eval_det, ← is_basis]
  simp only [funext (eval_apply T v)]

theorem at_unit (T : Op) : reachAll T up ↔ |T.b| = 1 := by
  rw [eval_test, form, act_up]
  simp [wedge, up]

theorem evaluation_index (T : Op) (v : Plane) (h : form T v ≠ 0) :
    indexOf (evaluate T v) = (form T v).natAbs := image_index h

end SplitArithmetic
