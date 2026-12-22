module

public import CubicLifts.Plane

/-! Lifting by injectivity on a residue class. The two-coordinate map will be
either (defining equation, projection) or (defining equation, tangency equation). -/

@[expose] public section
namespace CubicLifts

theorem zero_on_class {U V : Type} [AddCommGroup U] [AddCommGroup V] [Finite U]
    (ρ : U →+ V) (x₀ : U) (f : U → U)
    (hmap : ∀ x, ρ x = ρ x₀ → ρ (f x) = 0)
    (hinj : ∀ x y, ρ x = ρ x₀ → ρ y = ρ x₀ → f x = f y → x = y) :
    ∃! x, ρ x = ρ x₀ ∧ f x = 0 := by
  let S := {x : U // ρ x = ρ x₀}
  let g : S → S := fun x => ⟨f x.val + x₀, by rw [map_add, hmap _ x.property, zero_add]⟩
  have h : Function.Injective g := by
    intro x y he
    exact Subtype.ext (hinj x y x.property y.property (add_right_cancel (congrArg Subtype.val he)))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective h ⟨x₀,rfl⟩
  have hx' : f x.val = 0 := add_right_cancel
    ((show f x.val + x₀ = x₀ from congrArg Subtype.val hx).trans (zero_add _).symm)
  exact ⟨x.val, ⟨x.property,hx'⟩, fun y hy => hinj y x hy.1 x.property (hy.2.trans hx'.symm)⟩

variable {R K : Type} [CommRing R] [Field K]

/-- The residue map is onto and detects units. -/
structure LocalMap (ρ : R →+* K) : Prop where
  onto : Function.Surjective ρ
  unit : ∀ {a : R}, ρ a ≠ 0 → IsUnit a

variable {ρ : R →+* K}

theorem prim_reduce (ρ : R →+* K) {d : R × R} (hd : primitive d) :
    primitive (pairMap ρ d) :=
  hd.imp (fun h => h.map ρ) (fun h => h.map ρ)

theorem prim_lift (hr : LocalMap ρ) {d : R × R} (hd : primitive (pairMap ρ d)) :
    primitive d :=
  hd.imp (fun h => hr.unit h.ne_zero) (fun h => hr.unit h.ne_zero)

theorem pair_onto (hr : LocalMap ρ) (P : K × K) : ∃ Z, pairMap ρ Z = P := by
  obtain ⟨x,hx⟩ := hr.onto P.1
  obtain ⟨y,hy⟩ := hr.onto P.2
  exact ⟨(x,y), Prod.ext hx hy⟩

theorem pair_zero [Finite R] (hr : LocalMap ρ) (P : K × K) (f : R × R → R × R)
    (hm : ∀ Z, pairMap ρ Z = P → pairMap ρ (f Z) = 0)
    (hi : ∀ Z W, pairMap ρ Z = P → pairMap ρ W = P → f Z = f W → Z = W) :
    ∃! Z, pairMap ρ Z = P ∧ f Z = 0 := by
  obtain ⟨Z,hZ⟩ := pair_onto hr P
  let π : R × R →+ K × K := {
    toFun := pairMap ρ
    map_zero' := by simp [pairMap]
    map_add' := by intros; simp [pairMap] }
  rw [← hZ] at hm hi ⊢
  exact zero_on_class π Z f hm hi

theorem linear_unique {a b c d x y : R}
    (h : IsUnit (a*d - b*c)) (h₁ : a*x + b*y = 0) (h₂ : c*x + d*y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply h.mul_left_cancel
    linear_combination d*h₁ - b*h₂
  · apply h.mul_left_cancel
    linear_combination a*h₂ - c*h₁

/-- An identity for comparing two points in the same residue class. -/
def divided (c X Y : R × R) : R := X.1^2 + X.1*Y.1 + Y.1^2 + c.1

theorem reduce_divided {X Y : R × R} {P : K × K} (c : R × R)
    (hx : pairMap ρ X = P) (hy : pairMap ρ Y = P) :
    ρ (divided c X Y) = 3*P.1^2 + (pairMap ρ c).1 := by
  simp only [divided, map_add, map_mul, map_pow, ← pair_fst ρ X, ← pair_fst ρ Y, hx, hy]
  rw [pair_fst]; ring

theorem cubic_diff {X Y c : R × R} (h : cubic c X = cubic c Y) :
    divided c X Y * (X.1-Y.1) + (-(X.2+Y.2)) * (X.2-Y.2) = 0 := by
  unfold divided
  unfold cubic at h
  linear_combination h

theorem simple_lift [Finite R] (hr : LocalMap ρ) {c d : R × R} {P : K × K} {t : R}
    (hp : cubic (pairMap ρ c) P = 0)
    (ht : phase (pairMap ρ d) P = ρ t)
    (hn : jet (pairMap ρ c) (pairMap ρ d) P ≠ 0) :
    ∃! X, pairMap ρ X = P ∧ cubic c X = 0 ∧ phase d X = t := by
  have h := pair_zero hr P (fun X => (cubic c X, phase d X - t)) (by
    intro X hx
    exact Prod.ext (by change ρ (cubic c X) = 0; rw [map_cubic,hx,hp])
      (by change ρ (phase d X-t) = 0; rw [map_sub,map_phase,hx,ht,sub_self])) (by
    intro X Y hx hy he
    have h₁ := cubic_diff (show cubic c X = cubic c Y from congrArg Prod.fst he)
    have h₂ : d.1 * (X.1 - Y.1) + d.2 * (X.2 - Y.2) = 0 := by
      have hh : phase d X - t = phase d Y - t := congrArg Prod.snd he
      unfold phase at hh
      linear_combination hh
    have hu : IsUnit (divided c X Y * d.2 - (-(X.2+Y.2))*d.1) := by
      apply hr.unit
      convert hn using 1
      simp only [map_sub, map_mul, map_neg, map_add, reduce_divided c hx hy,
        ← pair_snd ρ X, ← pair_snd ρ Y, hx, hy, jet]
      simp only [pair_fst,pair_snd]
      ring
    obtain ⟨hx',hy'⟩ := linear_unique hu h₁ h₂
    exact Prod.ext (sub_eq_zero.mp hx') (sub_eq_zero.mp hy'))
  simpa only [Prod.mk_eq_zero, sub_eq_zero] using h

theorem transversality {c d P : K × K} (h₂ : (2:K) ≠ 0) (hs : smooth c)
    (hd : primitive d) (hp : ordinary c d P) :
    (3*P.1^2+c.1)*(2*d.1) - (-(P.2+P.2))*(3*d.2*(P.1+P.1)) ≠ 0 := by
  have hj := hp.1.2
  unfold jet at hj
  by_cases hv : d.2 = 0
  · have hu : d.1 ≠ 0 := hd.elim IsUnit.ne_zero (fun h => (h.ne_zero hv).elim)
    have hy : P.2 = 0 := by
      rw [hv,zero_mul,zero_add] at hj
      exact (mul_eq_zero.mp hj).resolve_left (mul_ne_zero h₂ hu)
    simpa only [hv,mul_zero,zero_mul,sub_zero] using
      mul_ne_zero (no_singularity hs hp.1.1 hy) (mul_ne_zero h₂ hu)
  · have hy : P.2 ≠ 0 := by
      intro h
      rw [h,mul_zero,add_zero] at hj
      exact (mul_ne_zero hv (no_singularity hs hp.1.1 h)) hj
    intro he
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₂) hy) hp.2
    unfold bend
    linear_combination d.2*he - 2*d.1*hj

theorem critical_lift [Finite R] (hr : LocalMap ρ) {c d : R × R} {P : K × K}
    (h₂ : (2:K) ≠ 0) (hs : smooth (pairMap ρ c)) (hd : primitive d)
    (hp : ordinary (pairMap ρ c) (pairMap ρ d) P) :
    ∃! X, pairMap ρ X = P ∧ contact c d X := by
  have h := pair_zero hr P (fun X => (cubic c X, jet c d X)) (by
    intro X hx
    exact Prod.ext (by change ρ (cubic c X) = 0; rw [map_cubic,hx,hp.1.1])
      (by change ρ (jet c d X) = 0; rw [map_jet,hx,hp.1.2])) (by
    intro X Y hx hy he
    have h₁ := cubic_diff (show cubic c X = cubic c Y from congrArg Prod.fst he)
    have h' : jet c d X = jet c d Y := congrArg Prod.snd he
    have h₂' : (3*d.2*(X.1+Y.1)) * (X.1 - Y.1) + (2*d.1) * (X.2 - Y.2) = 0 := by
      unfold jet at h'
      linear_combination h'
    have hu : IsUnit (divided c X Y * (2*d.1) - (-(X.2+Y.2))*(3*d.2*(X.1+Y.1))) := by
      apply hr.unit
      convert transversality h₂ hs (prim_reduce ρ hd) hp using 1
      simp only [map_sub, map_mul, map_neg, map_add, map_ofNat, reduce_divided c hx hy,
        ← pair_snd ρ X, ← pair_snd ρ Y, ← pair_fst ρ X, ← pair_fst ρ Y, hx, hy]
      rfl
    obtain ⟨hx',hy'⟩ := linear_unique hu h₁ h₂'
    exact Prod.ext (sub_eq_zero.mp hx') (sub_eq_zero.mp hy'))
  simpa only [contact, Prod.mk_eq_zero] using h

end CubicLifts
