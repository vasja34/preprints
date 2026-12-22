-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Bornology Real
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem max_eq_add_range_le_mul (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) = (|a - b| + |b - c| + |c - a|) / 2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith

theorem range_eq_cos_sin (p q r : EuclideanPlane) (θ : ℝ) :
    value_eq_zero_range (Set.range ![p, q, r]) θ + value_eq_zero_range (Set.range ![p, q, r]) (θ + π) =
      (|cosSin θ (p - q)| + |cosSin θ (q - r)| + |cosSin θ (r - p)|) / 2 := by
  simp only [range_eq_max_euclidean_plane, cos_sin_identity_range_eq_max, cos_sin_identity, max_eq_add_range_le_mul]

theorem range_eq_max_sin_cos_theory {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    value_eq_zero_range (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (cosSin θ !₂[a', 0]) (cosSin θ !₂[c', L]) := by
  refine le_antisymm (range_le_c fun i => ?_) (max_le
    (cos_sin_le_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (cos_sin_le_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1 : cosSin θ !₂[a, 0] ≤ cosSin θ !₂[a', 0] := by
    simpa only [cos_sin_eq_cos, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2 : cosSin θ !₂[c, L] ≤ cosSin θ !₂[c', L] := by
    simpa only [cos_sin_eq_cos, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]

theorem range_eq_max_range_le_mul {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    value_eq_zero_range (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (cosSin θ !₂[a, 0]) (cosSin θ !₂[c, L]) := by
  refine le_antisymm (range_le_c fun i => ?_) (max_le
    (cos_sin_le_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (cos_sin_le_range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1 : cosSin θ !₂[a', 0] ≤ cosSin θ !₂[a, 0] := by
    simpa only [cos_sin_eq_cos, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2 : cosSin θ !₂[c', L] ≤ cosSin θ !₂[c, L] := by
    simpa only [cos_sin_eq_cos, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]

theorem range_identity_euclidean_plane (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    value_eq_zero_range (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = value_eq_zero_range (Set.range k) θ := by
  have corner : ∀ x : ℝ, (∃ i, k i 0 = x) → cosSin θ !₂[x, -d] ≤ value_eq_zero_range (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (cos_sin_le_range k i θ)
    rw [cos_sin_eq_cos, cosSin]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have : Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (range_le_c ?_)
    (range_le_c fun i => cos_sin_le_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact cos_sin_le_range k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']

theorem range_eq_max_convex_hull_perimeters (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    value_eq_zero_range (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (cosSin θ !₂[a, -d]) (cosSin θ !₂[a', -d]) := by
  refine le_antisymm (range_le_c ?_) (max_le
    (cos_sin_le_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (cos_sin_le_range (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, cos_sin_eq_cos, cos_sin_eq_cos, cosSin]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

theorem cos_sin_le_max {p : EuclideanPlane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    cosSin θ p ≤ max (cosSin θ 0) (cosSin θ !₂[0, H]) := by
  rw [cos_sin_eq_zero, cos_sin_eq_cos, cosSin]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])

theorem range_identity_range_le_mul (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hvImpl : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    value_eq_zero_range (Set.range fun o : Option V => o.elim b y) θ - value_eq_zero_range (Set.range y) θ =
      value_eq_zero_range (Set.range ![0, !₂[0, H], b]) θ - value_eq_zero_range (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have edgeRangeLeMul : max (cosSin θ 0) (cosSin θ !₂[0, H]) ≤ value_eq_zero_range (Set.range y) θ :=
    max_le (hu ▸ cos_sin_le_range y u θ) (hvImpl ▸ cos_sin_le_range y v θ)
  rw [range_eq_max_nonempty, range_eq_max_euclidean_plane, range_eq_max, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := cos_sin_le_max (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans edgeRangeLeMul), max_eq_left hle, sub_self, sub_self]
  · have heq : value_eq_zero_range (Set.range y) θ = max (cosSin θ 0) (cosSin θ !₂[0, H]) :=
      le_antisymm (range_le_c fun w =>
        cos_sin_le_max (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) edgeRangeLeMul
    rw [heq, max_comm]

theorem cos_le_sin {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) : s * cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have hMinLeIffIdentity : s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := hMinLeIffIdentity.trans (le_tan (hs.trans hMinLeIffIdentity) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan

theorem cos_sin_bound_range_le_mul {p : EuclideanPlane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ) (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    cosSin θ p ≤ cosSin θ !₂[0, H] := by
  rw [cos_sin_eq_cos, cosSin, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π / 2) with hθ | hθ
  · have equationInProof := cos_le_sin (div_nonneg hY hH.le) h1 hθ
    have h0 : 0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at equationInProof
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans equationInProof
  · have equationInProof := cos_le_sin (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0 : 0 ≤ min (ϖ / H) (π / 2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at equationInProof
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem range_bound_range_le_mul (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    value_eq_zero_range (Set.range fun o : Option V => o.elim t base) θ ≤ value_eq_zero_range (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine range_le_c ?_
  rintro (_ | v)
  · simpa [hi] using cos_sin_le_range (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact cos_sin_le_range (Sum.elim base fun i => t + k i) (.inl v) θ

theorem range_bound_convex_hull_perimeters [Nonempty V'] (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane)
    (h : ∀ v, cosSin θ (base v) ≤ cosSin θ t) :
    value_eq_zero_range (Set.range fun o : Option V => o.elim t base) θ + value_eq_zero_range (Set.range k) θ ≤
      value_eq_zero_range (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : value_eq_zero_range (Set.range fun o : Option V => o.elim t base) θ ≤ cosSin θ t := by
    refine range_le_c ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2 : value_eq_zero_range (Set.range k) θ ≤ value_eq_zero_range (Set.range (Sum.elim base fun i => t + k i)) θ - cosSin θ t :=
    range_le_c fun i => by
      rw [le_sub_iff_add_le', ← cos_sin_identity_convex_hull_perimeters]
      exact cos_sin_le_range (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem range_bound_nonempty [Nonempty V'] {k : V' → EuclideanPlane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    value_eq_zero_range (Set.range k) θ ≤ δ :=
  range_le_c fun i => (le_abs_self _).trans ((cos_sin_le_norm θ _).trans (hk i))

omit [Fintype V'] in
theorem range_le_mul_convex_hull_perimeters [Nonempty V'] {k : V' → EuclideanPlane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : value_eq_zero_range (Set.range k) θ ≤ δ * s := by
  refine range_le_c fun i => ?_
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have hk1Impl : k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul hk1Impl ((sin_le h0).trans h1) hs hδ
  rw [cosSin]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]

end ArithmeticProofFramework.FlatRealization.SinCosTheory
