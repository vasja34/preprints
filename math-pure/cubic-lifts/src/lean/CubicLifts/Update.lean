module

public import CubicLifts.Discriminant

/-! One executable digit rule, including the meaning of a residual,
preservation of the previous digits and exclusion of a second answer. -/

@[expose] public section
namespace CubicLifts
variable {p k : ℕ} [Fact p.Prime]

def solve {K : Type} [Field K] (x y u v : K) : K × K :=
  let a := (u-v)/(x-y)
  (a,u-x*a)

theorem solve_iff {K : Type} [Field K] {x y : K} (hne : x ≠ y) (u v : K) (d : K × K) :
    (x*d.1+d.2 = u ∧ y*d.1+d.2 = v) ↔ d = solve x y u v := by
  have h := sub_ne_zero.mpr hne
  constructor
  · rintro ⟨h₁,h₂⟩
    have e : d.1 = (u-v)/(x-y) := by
      rw [eq_div_iff h]
      linear_combination h₁-h₂
    exact Prod.ext e (by simp only [solve,← e]; linear_combination h₁)
  · rintro rfl
    simp only [solve]
    constructor
    · ring
    · field_simp; ring

def update (c : Level p k × Level p k) (v : ZMod p × ZMod p) :=
  shift c (stride p k) (v.1.val,v.2.val)

theorem preserves_lower (c : Level p k × Level p k) (v : ZMod p × ZMod p) :
    lower p k (update c v).1 = lower p k c.1 ∧ lower p k (update c v).2 = lower p k c.2 := by
  simp [update,shift]

theorem all_updates (c c' : Level p k × Level p k)
    (h₁ : lower p k c'.1 = lower p k c.1) (h₂ : lower p k c'.2 = lower p k c.2) :
    ∃ v, c' = update c v := by
  obtain ⟨u,hu⟩ := (block_param _ _).mp h₁
  obtain ⟨v,hv⟩ := (block_param _ _).mp h₂
  exact ⟨(u,v),Prod.ext hu hv⟩

theorem residual_digit {r : Level p k} (h : lower p k r = 0) :
    ∃! i, r = digit p k i := by
  obtain ⟨i,hi⟩ := (block_param 0 r).mp (h.trans (map_zero _).symm)
  rw [zero_add] at hi
  exact ⟨i,hi,fun j hj => digit_injective p k (hj.symm.trans hi)⟩

structure RowData (c : Level p k × Level p k) (m : Level p k) where
  P : ZMod p × ZMod p
  ho : ordinary (pairMap (reduce p k) c) (-(reduce p k m),1) P
  t : Level p k
  ht : reduce p k t = phase (-(reduce p k m),1) P
  r : ZMod p
  hr : lineDisc c m t = digit p k r

namespace RowData
variable {c : Level p k × Level p k} {m : Level p k} (U V : RowData c m)

def target : ZMod p := -U.r / multiplier (reduce p k m) U.P.1

theorem equation (hp : 5 ≤ p) (v : ZMod p × ZMod p) :
    lineDisc (update c v) m U.t = 0 ↔ U.P.1*v.1+v.2 = U.target := by
  rw [update,digit_variation U.ho U.ht,U.hr,digit,← mul_add]
  have e (z : Level p k) : stride p k*z = 0 ↔ reduce p k z = 0 := by
    simpa only [mul_zero,map_zero] using (stride_cancel (x := z) (y := 0))
  rw [e,map_add,map_natCast,ZMod.natCast_zmod_val,map_mul,map_add,map_mul,map_natCast,
    ZMod.natCast_zmod_val,map_natCast,ZMod.natCast_zmod_val,map_natCast,ZMod.natCast_zmod_val]
  have hm : reduce p k (multiplier m (U.P.1.val : Level p k)) =
      multiplier (reduce p k m) U.P.1 := by simp [multiplier,map_ofNat]
  rw [hm, target,eq_div_iff (weight_unit hp U.ho),mul_comm _ (multiplier _ _)]
  constructor <;> intro h <;> linear_combination h

def nextDigit := solve U.P.1 V.P.1 U.target V.target

theorem unique_update (hp : 5 ≤ p) (hne : U.P.1 ≠ V.P.1) (v : ZMod p × ZMod p) :
    (lineDisc (update c v) m U.t = 0 ∧ lineDisc (update c v) m V.t = 0) ↔
      v = U.nextDigit V := by
  rw [U.equation hp,V.equation hp]
  exact solve_iff hne _ _ _

theorem step_correct (hp : 5 ≤ p) (hne : U.P.1 ≠ V.P.1) (c' : Level p k × Level p k)
    (h₁ : lower p k c'.1 = lower p k c.1) (h₂ : lower p k c'.2 = lower p k c.2)
    (hU : lineDisc c' m U.t = 0) (hV : lineDisc c' m V.t = 0) :
    c' = update c (U.nextDigit V) := by
  obtain ⟨v,rfl⟩ := all_updates c c' h₁ h₂
  rw [(U.unique_update V hp hne v).mp ⟨hU,hV⟩]

end RowData
end CubicLifts
