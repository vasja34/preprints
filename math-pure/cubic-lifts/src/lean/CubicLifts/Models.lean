module

public import CubicLifts.Orbit
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Counting coefficient models and fixed points of the scaling action.
The action is used for counting and for transporting witnesses, never for
identifying two unknown coefficient pairs. -/

@[expose] public section
namespace CubicLifts
open Finset MulAction
variable {p : ℕ} [Fact p.Prime]

abbrev Model (p : ℕ) := {c : ZMod p × ZMod p // smooth c}

def singularPoint (r : ZMod p) := (-3*r^2,2*r^3)

def parameter (c : ZMod p × ZMod p) := -3*c.2 / (2*c.1)

theorem sing_left (hp : 5 ≤ p) (r : ZMod p) : parameter (singularPoint r) = r := by
  by_cases hr : r = 0
  · simp [hr,parameter,singularPoint]
  have h₂ := two_ne (p := p) hp
  have h₃ := three_ne (p := p) hp
  simp only [parameter,singularPoint]
  rw [div_eq_iff (mul_ne_zero h₂ (mul_ne_zero (neg_ne_zero.mpr h₃) (pow_ne_zero _ hr)))]
  ring

theorem sing_right (hp : 5 ≤ p) (c : ZMod p × ZMod p) (h : 4*c.1^3+27*c.2^2 = 0) :
    singularPoint (parameter c) = c := by
  have h₂ := two_ne (p := p) hp
  have h₃ := three_ne (p := p) hp
  by_cases ha : c.1 = 0
  · have h27 : (27:ZMod p) ≠ 0 := by rw [show (27:ZMod p) = 3^3 by ring]; exact pow_ne_zero 3 h₃
    have hb : c.2 = 0 := by simpa [ha,h27] using h
    exact Prod.ext (by simp [parameter,singularPoint,ha]) (by simp [parameter,singularPoint,ha,hb])
  have hd := mul_ne_zero h₂ ha
  ext
  · simp only [singularPoint,parameter,div_pow,← mul_div_assoc]
    rw [div_eq_iff (pow_ne_zero 2 hd)]
    linear_combination -h
  · simp only [singularPoint,parameter,div_pow,← mul_div_assoc]
    rw [div_eq_iff (pow_ne_zero 3 hd)]
    linear_combination -2*c.2*h

theorem smooth_count (hp : 5 ≤ p) : Nat.card (Model p) = p*(p-1) := by
  classical
  let S := {c : ZMod p × ZMod p // 4*c.1^3+27*c.2^2 = 0}
  let e : ZMod p ≃ S :=
    { toFun := fun r => ⟨singularPoint r,by simp only [singularPoint];ring⟩
      invFun := fun c => parameter c.val
      left_inv := sing_left hp
      right_inv := fun c => Subtype.ext (sing_right hp _ c.property) }
  change Nat.card {c : ZMod p × ZMod p // ¬4*c.1^3+27*c.2^2 = 0} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_prod,
    ← Fintype.card_congr e,ZMod.card,Nat.mul_sub,Nat.mul_one]

def scaling (g : (ZMod p)ˣ) (c : Model p) : Model p :=
  ⟨Raw.scale g.val c.val,by
    have h := mul_ne_zero (pow_ne_zero 12 g.ne_zero) c.property
    intro he
    apply h
    simp only [Raw.scale] at he
    linear_combination he⟩

instance weightedAction : MulAction (ZMod p)ˣ (Model p) where
  smul := scaling
  one_smul c := by
    change scaling 1 c = c
    apply Subtype.ext; simp [scaling,Raw.scale]
  mul_smul u v c := by
    change scaling (u*v) c = scaling u (scaling v c)
    apply Subtype.ext; simp [scaling,Raw.scale,mul_pow,mul_assoc]

abbrev Orbits (p : ℕ) [Fact p.Prime] := Quotient (orbitRel (ZMod p)ˣ (Model p))

theorem fixed_iff (g : (ZMod p)ˣ) (c : Model p) :
    c ∈ fixedBy (Model p) g ↔
    ((g.val^4 = 1 ∨ c.val.1 = 0) ∧ (g.val^6 = 1 ∨ c.val.2 = 0)) := by
  rw [mem_fixedBy,Subtype.ext_iff]
  change (g.val^4*c.val.1,g.val^6*c.val.2) = c.val ↔ _
  rw [Prod.ext_iff]
  have e (x y : ZMod p) : x*y = y ↔ x = 1 ∨ y = 0 := by
    rw [← sub_eq_zero,← sub_one_mul,mul_eq_zero,sub_eq_zero]
  exact and_congr (e _ _) (e _ _)

end CubicLifts
