module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

/-! With no rational root, Frobenius cycles the three roots and preserves
their alternating product. The resulting square descends to the base field. -/

@[expose] public section
namespace CubicLifts

open Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem fixed_preimage (φ : ZMod p →+* K) {x : K} (h : x^p = x) :
    ∃ r, φ r = x := by
  have hh := (splits_X_pow_char_sub_X (ZMod p) p).roots_map φ
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X] at hh
  have hx : x ∈ (X^p - X : K[X]).roots := by
    rw [mem_roots (X_pow_sub_X_ne_zero (Nat.Prime.one_lt Fact.out))]
    simp [IsRoot,h]
  rw [hh, Multiset.mem_map] at hx
  obtain ⟨r,_,hr⟩ := hx
  exact ⟨r,hr⟩

theorem cycle_sign {u v w : K} (hu : u^p = v ∨ u^p = w)
    (hv : v^p = u ∨ v^p = w) (hw : w^p = u ∨ w^p = v)
    (h₁ : u ≠ v) (h₂ : u ≠ w) (h₃ : v ≠ w) :
    ((u-v)*(u-w)*(v-w))^p = (u-v)*(u-w)*(v-w) := by
  have inj : Function.Injective (fun x : K => x^p) := frobenius_inj K p
  rw [mul_pow, mul_pow, sub_pow_char, sub_pow_char, sub_pow_char]
  rcases hu with h | h
  · have hw' := hw.resolve_right (fun e => h₂ (inj (h.trans e.symm)))
    have hv' := hv.resolve_left (fun e => h₃ (inj (e.trans hw'.symm)))
    rw [h, hw', hv']
    ring
  · have hv' := hv.resolve_right (fun e => h₁ (inj (h.trans e.symm)))
    have hw' := hw.resolve_left (fun e => h₃ (inj (hv'.trans e.symm)))
    rw [h, hw', hv']
    ring

theorem cubic_sign (P : Cubic (ZMod p)) (ha : P.a ≠ 0)
    (h : ∀ t, P.a*t^3 + P.b*t^2 + P.c*t + P.d ≠ 0) : IsSquare P.discr := by
  by_cases he : P.discr = 0
  · rw [he]; exact IsSquare.zero
  let L := AlgebraicClosure (ZMod p)
  let φ := algebraMap (ZMod p) L
  obtain ⟨u,v,w,h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := φ) ha).mp
    (IsAlgClosed.splits _)
  obtain ⟨h₁,h₂,h₃⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp he
  have base (t) : (φ t)^p = φ t := by rw [← map_pow, ZMod.pow_card]
  have perm (x : L) (hx : x ∈ ({u,v,w} : Multiset L)) :
      (x^p = u ∨ x^p = v ∨ x^p = w) ∧ x^p ≠ x := by
    have mem (z : L) : z ∈ ({u,v,w} : Multiset L) ↔
        φ P.a*z^3 + φ P.b*z^2 + φ P.c*z + φ P.d = 0 := by
      rw [← h3]
      exact Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero (show φ P.a ≠ 0 by exact (map_ne_zero φ).mpr ha)) _
    replace hx := (mem _).mp hx
    constructor
    · suffices x^p ∈ ({u,v,w} : Multiset L) by simpa using this
      rw [mem]
      have k := congrArg (frobenius L p) hx
      simp only [map_add, map_mul, map_pow, map_zero, frobenius_def, base] at k
      exact k
    · intro e
      obtain ⟨r,rfl⟩ := fixed_preimage φ e
      exact h r (φ.injective (by simpa using hx))
  obtain ⟨hu,nu⟩ := perm u (by simp)
  obtain ⟨hv,nv⟩ := perm v (by simp)
  obtain ⟨hw,nw⟩ := perm w (by simp)
  have hc := cycle_sign (hu.resolve_left nu) (hv.imp_right (·.resolve_left nv))
    (hw.imp_right (·.resolve_right nw)) h₁ h₂ h₃
  obtain ⟨r,hr⟩ := fixed_preimage φ hc
  refine ⟨P.a*P.a*r, φ.injective ?_⟩
  rw [Cubic.discr_eq_prod_three_roots ha h3]
  simp only [map_mul, hr]
  ring

end CubicLifts
