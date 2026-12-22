module

public import CubicLifts.Criterion

/-! Straightening a quadratic factor by a change of local parameter.
All units in the proof are detected in the residue field. -/

@[expose] public section
namespace CubicLifts

open Finset
variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}

theorem unit_square [Finite R] (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0)
    {u v : R} (hu : ρ u ≠ 0) (he : ρ v = ρ u) :
    ∃ s, ρ s = 1 ∧ s^2*u = v := by
  have h := zero_on_class ρ.toAddMonoidHom 1 (fun s => s^2*u-v)
  rw [show ρ.toAddMonoidHom 1 = 1 from map_one ρ] at h
  suffices ∃! s, ρ s = 1 ∧ s^2*u-v = 0 by
    obtain ⟨s,⟨hs,he'⟩,_⟩ := this
    exact ⟨s,hs,sub_eq_zero.mp he'⟩
  apply h
  · intro x hx
    change ρ x = 1 at hx
    simp [hx,he]
  · intro x y hx hy hxy
    change ρ x = 1 at hx
    change ρ y = 1 at hy
    have h' : IsUnit ((x+y)*u) := hr.unit (by
      rw [map_mul,map_add,hx,hy,one_add_one_eq_two]; exact mul_ne_zero h₂ hu)
    apply h'.mul_left_cancel
    linear_combination hxy

def HasDifference (f : R → R) : Prop := ∀ x y, ∃ r, f x - f y = (x-y)*r

theorem rescaling_inj (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0)
    {b c : R → R} (hb : HasDifference b) (hc : HasDifference c) {x y s t u : R}
    (hy : ρ y = 0) (hn : ρ (c x) ≠ 0) (hs : ρ s = 1 ∧ s^2*c x = u*b x)
    (ht : ρ t = 1 ∧ t^2*c y = u*b y) (he : x*s = y*t) : x = y := by
  obtain ⟨r,hr'⟩ := hb x y
  obtain ⟨l,hl⟩ := hc x y
  let v := (s+t)*c x
  let w := u*r-t^2*l
  have e : (s-t)*v = (x-y)*w := by
    unfold v w
    linear_combination hs.2 - ht.2 + u*hr' - t^2*hl
  have h : IsUnit (s*v+y*w) := by
    apply hr.unit
    simpa only [v,map_add,map_mul,hy,zero_mul,add_zero,hs.1,one_mul,ht.1,
      one_add_one_eq_two] using mul_ne_zero h₂ hn
  apply h.mul_left_cancel
  linear_combination v*he - y*e

variable [Fintype R] [DecidableEq R] [DecidableEq K]

def squareCount (v : R) := #{x : R | x^2 = v}

theorem straighten (hr : LocalMap ρ) (h₂ : (2:K) ≠ 0)
    {b c : R → R} (hb : HasDifference b) (hc : HasDifference c) {δ u : R}
    (hδ : ρ δ = 0) (hu : ρ u ≠ 0)
    (he : ∀ x, ρ x = 0 → ρ (u*b x) = ρ (c x) ∧ ρ (c x) ≠ 0) :
    #{x : R | ρ x = 0 ∧ x^2*b x = δ*c x} = squareCount (u*δ) := by
  let S := {x : R // ρ x = 0}
  have h (x : S) := unit_square hr h₂ (he x x.property).2 (he x x.property).1
  let s (x : S) := (h x).choose
  have hs (x : S) : ρ (s x) = 1 ∧ (s x)^2*c x = u*b x := (h x).choose_spec
  let f : S → S := fun x => ⟨x.val*s x,by rw [map_mul,x.property,zero_mul]⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext (rescaling_inj hr h₂ hb hc y.property (he x x.property).2
      (hs x) (hs y) (congrArg Subtype.val eq))
  have key (x : S) : x.val^2*b x = δ*c x ↔ (f x).val^2 = u*δ := by
    change _ ↔ (x.val*s x)^2 = u*δ
    have cc := hr.unit (he x x.property).2
    constructor
    · intro hx
      apply cc.mul_left_cancel
      linear_combination x.val^2*(hs x).2 + u*hx
    · intro hx
      apply (hr.unit hu).mul_left_cancel
      linear_combination c x*hx - x.val^2*(hs x).2
  refine card_bij (fun x hx => (f ⟨x,(mem_filter.mp hx).2.1⟩).val) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(key _).mp (mem_filter.mp hx).2.2⟩
  · intro x hx y hy eq
    exact congrArg Subtype.val (inj (Subtype.ext eq))
  · intro y hy
    have hh := (mem_filter.mp hy).2
    have hz : ρ y = 0 := by
      have e := congrArg ρ hh
      rw [map_pow,map_mul,hδ,mul_zero,sq_eq_zero_iff] at e
      exact e
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨y,hz⟩
    have ha : (f x).val^2 = u*δ := by rw [hx]; exact hh
    exact ⟨x.val,mem_filter.mpr ⟨mem_univ _,x.property,(key x).mpr ha⟩,congrArg Subtype.val hx⟩

end CubicLifts
