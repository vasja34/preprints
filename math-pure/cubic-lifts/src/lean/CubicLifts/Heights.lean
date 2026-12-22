module

public import CubicLifts.Tower

/-! Reading one marked height and using two heights to determine the lift. -/
@[expose] public section
namespace CubicLifts

variable {R K : Type} [CommRing R] [Field K] {ρ : R →+* K}

/-- The exact finite difference of the two tangency equations reduces to the
row (x,1). No choice of a horizontal or vertical chart is needed. -/
theorem contact_row (hr : LocalMap ρ) {c c' d X Y : R × R} {P : K × K}
    (h₂ : (2:K) ≠ 0) (hd : primitive d)
    (hp : bend (pairMap ρ d) P ≠ 0)
    (hx : pairMap ρ X = P ∧ contact c d X)
    (hy : pairMap ρ Y = P ∧ contact c' d Y)
    (he : phase d X = phase d Y) :
    ∃ r, ρ r = P.1 ∧ r * (c'.1 - c.1) + (c'.2 - c.2) = 0 := by
  obtain ⟨z,rfl⟩ := phase_param hd he
  have hz : ρ z = 0 := by
    apply slide_inj (prim_reduce ρ hd) (pairMap ρ X)
    rw [slide_zero,hx.1,← hx.1]
    simpa [pairMap,slide] using hy.1.trans hx.1.symm
  let a := 2*bend d X + 3*d.2^3*z
  have ha : IsUnit a := by
    apply hr.unit
    simpa [a,map_ofNat,hz,hx.1] using mul_ne_zero h₂ hp
  let b := z * (bend d X + d.2^3*z)
  have hb : ρ b = 0 := by simp [b,hz]
  have hj : d.2*(c'.1-c.1) + a*z = 0 := by
    have hf := hy.2.2
    rw [jet_slide] at hf
    have hg := hx.2.2
    unfold jet at hf hg
    unfold a
    linear_combination hf - hg
  have hf : (X.1 + d.2*z)*(c'.1-c.1) + (c'.2-c.2) + b*z = 0 := by
    have h := hy.2.1
    have h' := cubic_slide c d X z
    rw [hx.2.1,hx.2.2] at h'
    unfold cubic at h h'
    simp only [slide] at h h'
    unfold b
    linear_combination h - h'
  obtain ⟨u,hu⟩ := ha
  refine ⟨X.1+d.2*z - ↑u⁻¹*b*d.2,?_,?_⟩
  · simp [hz,hb,← hx.1]
  · rw [← hu] at hj
    linear_combination hf - ↑u⁻¹*b * hj + b*z*u.mul_inv

theorem two_rows (hr : LocalMap ρ) {c c' : R × R} {P Q : K × K} (hne : P.1 ≠ Q.1)
    (hP : ∃ r, ρ r = P.1 ∧ r * (c'.1 - c.1) + (c'.2 - c.2) = 0)
    (hQ : ∃ s, ρ s = Q.1 ∧ s * (c'.1 - c.1) + (c'.2 - c.2) = 0) : c = c' := by
  obtain ⟨r,hr',h₁⟩ := hP
  obtain ⟨s,hs',h₂⟩ := hQ
  have hu := hr.unit (a := r-s) (by rw [map_sub,hr',hs']; exact sub_ne_zero.mpr hne)
  have h : c'.1 - c.1 = 0 := by apply hu.mul_left_cancel; linear_combination h₁ - h₂
  rw [h,mul_zero,zero_add] at h₁
  exact Prod.ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp h₁).symm

variable {p k : ℕ} [Fact p.Prime]

theorem two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp h)

theorem third_member (hp : 5 ≤ p) (t t' : Level p k) :
    ∃ w, lower p k t = lower p k w ∧ reduce p k w = reduce p k t ∧ t ≠ w ∧ t' ≠ w := by
  have h := stride_ne p k
  by_cases he : t' = t + stride p k
  · refine ⟨t - stride p k, by simp, by simp, by intro hh; apply h; linear_combination hh, ?_⟩
    rw [he]
    intro hh
    have hu := (level_map p k).unit (a := 2) (by rw [map_ofNat]; exact two_ne hp)
    apply h
    apply hu.mul_left_cancel
    linear_combination hh
  · exact ⟨t + stride p k, by simp, by simp, by simp [h], he⟩

theorem same_height (hp : 5 ≤ p) {c c' d X Y : Level p k × Level p k} {P : ZMod p × ZMod p}
    (hs : smooth (pairMap (reduce p k) c)) (hd : primitive d)
    (hc : pairMap (reduce p k) c' = pairMap (reduce p k) c)
    (ho : ordinary (pairMap (reduce p k) c) (pairMap (reduce p k) d) P)
    (hx : pairMap (reduce p k) X = P ∧ contact c d X)
    (hy : pairMap (reduce p k) Y = P ∧ contact c' d Y)
    (he : harmonic c d = harmonic c' d) : phase d X = phase d Y := by
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := third_member hp (phase d X) (phase d Y)
  have ht : reduce p k (phase d X) = phase (pairMap (reduce p k) d) P := by rw [map_phase,hx.1]
  have hr := level_map p k
  obtain ⟨b,hb⟩ := profile_parity hr (two_ne hp) hs hd ho hx
  obtain ⟨b',hb'⟩ := profile_parity hr (two_ne hp) (hc.symm ▸ hs : smooth (pairMap (reduce p k) c'))
    hd (by rw [hc]; exact ho) hy
  have hg := equal_shift p k he _ _ hw
  by_contra h
  rw [hb _ ht, hb _ (h₁.trans ht), hb' _ ht, hb' _ (h₁.trans ht),
    ite_eq_left rfl, ite_eq_right h₂, ite_eq_right (Ne.symm h), ite_eq_right h₃] at hg
  simp at hg

theorem measured_row (hp : 5 ≤ p) {c c' d : Level p k × Level p k} {P : ZMod p × ZMod p}
    (hs : smooth (pairMap (reduce p k) c)) (hd : primitive d)
    (hc : pairMap (reduce p k) c' = pairMap (reduce p k) c)
    (ho : ordinary (pairMap (reduce p k) c) (pairMap (reduce p k) d) P)
    (he : harmonic c d = harmonic c' d) :
    ∃ r, reduce p k r = P.1 ∧ r * (c'.1 - c.1) + (c'.2 - c.2) = 0 := by
  have hr := level_map p k
  obtain ⟨X,hx,_⟩ := critical_lift hr (two_ne hp) hs hd ho
  obtain ⟨Y,hy,_⟩ := critical_lift hr (two_ne hp) (hc.symm ▸ hs : smooth (pairMap (reduce p k) c'))
    hd (P := P) (by rw [hc]; exact ho)
  exact contact_row hr (two_ne hp) hd ho.2 hx hy (same_height hp hs hd hc ho hx hy he)

end CubicLifts
