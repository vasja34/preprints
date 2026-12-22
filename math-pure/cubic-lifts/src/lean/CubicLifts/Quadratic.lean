module

public import CubicLifts.Magnitude
public import Mathlib.FieldTheory.Finite.Basic

/-! Quadratic phases over an odd prime power. The two facts needed for
distance are the common norm and equality of squares for unit weights. -/
@[expose] public section
namespace CubicLifts
open Finset ComplexConjugate
noncomputable section
variable {p k : ℕ} [Fact p.Prime]

def quadratic (u : Level p k) : ℂ := ∑ x, ZMod.stdAddChar (u*x^2)

theorem two_squares (hp : 5 ≤ p) (u : Level p k) (hu : IsUnit u) :
    ∃ x y, (x : Level p k)^2 + y^2 = u := by
  obtain ⟨a,b,h⟩ := ZMod.sq_add_sq p (reduce p k u)
  obtain ⟨x,hx⟩ := (level_map p k).onto a
  obtain ⟨y,hy⟩ := (level_map p k).onto b
  have e : reduce p k (x^2 + y^2) = reduce p k u := by rw [map_add,map_pow,map_pow,hx,hy,h]
  obtain ⟨s,_,hs⟩ := unit_square (level_map p k) (two_ne hp) (e ▸ (hu.map (reduce p k)).ne_zero :
    reduce p k (x^2+y^2) ≠ 0) e.symm
  exact ⟨s*x,s*y,by rw [mul_pow,mul_pow,← mul_add,hs]⟩

theorem quadratic_sq (hp : 5 ≤ p) (u : Level p k) (hu : IsUnit u) :
    quadratic u ^ 2 = quadratic (1 : Level p k) ^ 2 := by
  obtain ⟨a,b,h⟩ := two_squares hp u hu
  let f : Level p k × Level p k → Level p k × Level p k :=
    fun (x,y) => (a*x-b*y,b*x+a*y)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply Prod.ext
    · apply hu.mul_left_cancel
      rw [← h]
      dsimp
      linear_combination a*h₁+b*h₂
    · apply hu.mul_left_cancel
      rw [← h]
      dsimp
      linear_combination a*h₂-b*h₁
  rw [quadratic,quadratic,sq,sq,sum_mul_sum,sum_mul_sum,← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  apply Fintype.sum_bijective f ⟨hi,Finite.surjective_of_injective hi⟩
  rintro ⟨x,y⟩
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  dsimp [f]
  rw [← h]
  ring

theorem quadratic_norm (p k : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ‖quadratic (1 : Level p k)‖ = Real.sqrt ↑(p^(k+2)) := by
  let f : Level p k × Level p k → Level p k × Level p k := fun (x,y) => (x-y,x+y)
  have hi : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have ht : IsUnit (2 : Level p k) := (level_map p k).unit (by rw [map_ofNat];exact two_ne hp)
    apply Prod.ext
    · apply ht.mul_left_cancel
      dsimp
      linear_combination h₁+h₂
    · apply ht.mul_left_cancel
      dsimp
      linear_combination h₂-h₁
  have e : quadratic (1 : Level p k) * conj (quadratic (1 : Level p k)) = ↑(p^(k+2)) := by
    rw [quadratic,map_sum,sum_mul_sum,← Fintype.sum_prod_type']
    let g : Level p k × Level p k → ℂ := fun t => ZMod.stdAddChar (t.2*t.1)
    trans ∑ t, g t
    · apply Fintype.sum_bijective f ⟨hi,Finite.surjective_of_injective hi⟩
      rintro ⟨x,y⟩
      dsimp [g,f]
      rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [Fintype.sum_prod_type]
    simp only [g,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
    simp
  rw [product_norm] at e
  have t : ‖quadratic (1 : Level p k)‖^2 = (↑(p^(k+2)) : ℝ) := by exact_mod_cast e
  rw [← t,Real.sqrt_sq (norm_nonneg _)]

end
end CubicLifts
