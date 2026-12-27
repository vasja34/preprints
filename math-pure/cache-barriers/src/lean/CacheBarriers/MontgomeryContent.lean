module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Montgomery Differential-Addition Content Formula and DAG Path-Weight Propagation

Formalizes Theorem 4(a):
- Exact biquadratic discriminant identity `biquadratic_discriminant` and chord
  midpoint identity `chord_middle`.
- Multihomogeneous rescaling laws `xadd_rescale` (weights `(2, 2, 1)`) and
  `xdbl_rescale` (weight `4`).
- **Proved** (not assumed!) non-vanishing / primitivity of `(F, T, H)` and of
  `xDBL` modulo any maximal ideal whenever `2 * (A^2 - 4)` is a unit
  (`fth_primitive_mod_maximal`, `xdbl_primitive_mod_maximal`).
- **Derived** unit proportionality `lambda_is_unit_from_primitive` and the exact
  discrete-valuation content laws `content_xadd_valuation` and
  `content_xdbl_valuation`:
    `c(R_+) = 2*c(P) + 2*c(Q) + c(D) + v(d_0 * e_0)`,   `c(R_2) = 4*c(P)`.
- Inductive DAG propagation `dag_weight_propagation` showing how unnormalized
  addition/doubling chains propagate local content with edge weights `(2, 2, 1)`
  and `4`.
-/

namespace CacheBarriers

section BiquadraticIdentities

variable {R : Type*} [CommRing R]

/-- Biquadratic coordinates `(F, T, H)` for Montgomery curve `By^2 = x^3 + Ax^2 + x`. -/
def montF (x z y w : R) : R := (x * y - z * w) ^ 2
def montH (x z y w : R) : R := (x * w - z * y) ^ 2
def montT (A x z y w : R) : R :=
  2 * ((x * y + z * w) * (x * w + z * y) + 2 * A * x * y * z * w)

/-- Unnormalized differential addition `R_+ = (e * F, d * H)`. -/
def xaddRaw (x z y w d e : R) : R × R :=
  (e * montF x z y w, d * montH x z y w)

/-- Unnormalized doubling `R_2 = ((x^2 - z^2)^2, 4xz(x^2 + Axz + z^2))`. -/
def xdblRaw (A x z : R) : R × R :=
  ((x ^ 2 - z ^ 2) ^ 2, 4 * x * z * (x ^ 2 + A * x * z + z ^ 2))

theorem biquadratic_discriminant (x z y w A : R) :
    (montT A x z y w) ^ 2 - 4 * montF x z y w * montH x z y w =
      16 * x * z * y * w * (x ^ 2 + A * x * z + z ^ 2) * (y ^ 2 + A * y * w + w ^ 2) := by
  unfold montT montF montH
  ring

theorem chord_middle (x y A : R) :
    2 * ((x * y + 1) * (x + y) + 2 * A * x * y) =
      2 * ((x ^ 3 + A * x ^ 2 + x) + (y ^ 3 + A * y ^ 2 + y) - (A + x + y) * (x - y) ^ 2) := by
  ring

theorem xadd_rescale (x z y w d e f g h : R) :
    xaddRaw (f * x) (f * z) (g * y) (g * w) (h * d) (h * e) =
      ((f * g) ^ 2 * h * (xaddRaw x z y w d e).1,
       (f * g) ^ 2 * h * (xaddRaw x z y w d e).2) := by
  unfold xaddRaw montF montH
  apply Prod.ext <;> simp only <;> ring

theorem xdbl_rescale (A x z f : R) :
    xdblRaw A (f * x) (f * z) =
      (f ^ 4 * (xdblRaw A x z).1, f ^ 4 * (xdblRaw A x z).2) := by
  unfold xdblRaw
  apply Prod.ext <;> simp only <;> ring

end BiquadraticIdentities

/-! ### Proved primitivity modulo the residue field (requires `2 * (A^2 - 4) ≠ 0`) -/

section ResidueFieldPrimitivity

variable {κ : Type*} [Field κ]

private theorem sq_eq_zero_of_field (a : κ) (h : a ^ 2 = 0) : a = 0 :=
  mul_self_eq_zero.mp (by simpa [sq] using h)

/-- Over any field `κ` with `2 * (A^2 - 4) ≠ 0`, two nonzero projective points `(x, z)` and
    `(y, w)` never send `(F, T, H)` to `(0, 0, 0)`. -/
theorem fth_primitive_mod_maximal (A x z y w : κ)
    (hgood : (2 : κ) * (A ^ 2 - 4) ≠ 0)
    (hp : x ≠ 0 ∨ z ≠ 0) (hq : y ≠ 0 ∨ w ≠ 0) :
    montF x z y w ≠ 0 ∨ montT A x z y w ≠ 0 ∨ montH x z y w ≠ 0 := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨hF, hT, hH⟩
  have h2ne : (2 : κ) ≠ 0 := left_ne_zero_of_mul hgood
  have hA2 : A ^ 2 - 4 ≠ 0 := right_ne_zero_of_mul hgood
  have hF0 : x * y - z * w = 0 := sq_eq_zero_of_field _ hF
  have hH0 : x * w - z * y = 0 := sq_eq_zero_of_field _ hH
  have hxy : x * y = z * w := sub_eq_zero.mp hF0
  have hxw : x * w = z * y := sub_eq_zero.mp hH0
  have hz : z ≠ 0 := by
    intro hz0
    have hx : x ≠ 0 := hp.resolve_right (not_not.mpr hz0)
    rw [hz0, zero_mul] at hxy hxw
    have hy0 : y = 0 := (mul_eq_zero.mp hxy).resolve_left hx
    have hw0 : w = 0 := (mul_eq_zero.mp hxw).resolve_left hx
    exact hq.elim (· hy0) (· hw0)
  have hw : w ≠ 0 := by
    intro hw0
    have hy : y ≠ 0 := hq.resolve_right (not_not.mpr hw0)
    rw [hw0, mul_zero] at hxy hxw
    have hx0 : x = 0 := (mul_eq_zero.mp hxy).resolve_right hy
    have hz0 : z = 0 := (mul_eq_zero.mp hxw.symm).resolve_right hy
    exact hp.elim (· hx0) (· hz0)
  have hsq : x ^ 2 = z ^ 2 := by
    have hmul : (x * y) * (x * w) = (z * w) * (z * y) := by rw [hxy, hxw]
    have hy : y ≠ 0 := by
      intro hy0
      rw [hy0, mul_zero] at hxy
      exact hz ((mul_eq_zero.mp hxy.symm).resolve_right hw)
    have hfac : (x ^ 2 - z ^ 2) * (y * w) = 0 := by
      linear_combination hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hy hw))
  have hpm : x = z ∨ x = -z := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have h4 : (4 : κ) ≠ 0 := by
    have : (4 : κ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  rcases hpm with hxz | hneg
  · rw [hxz] at hxw hT
    have hyw : y = w := mul_left_cancel₀ hz (by linear_combination hxw.symm)
    rw [hyw] at hT
    have hTeval : montT A z z w w = 4 * (A + 2) * (z * w) ^ 2 := by
      unfold montT; ring
    rw [hTeval] at hT
    have hAp2 : A + 2 ≠ 0 := by
      intro h0
      apply hA2
      have : A ^ 2 - 4 = (A + 2) * (A - 2) := by ring
      rw [this, h0, zero_mul]
    have hzw2 : (z * w) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hz hw)
    exact mul_ne_zero (mul_ne_zero h4 hAp2) hzw2 hT
  · rw [hneg] at hxw hT
    have hyw : y = -w := by
      have hsum : z * (y + w) = 0 := by linear_combination -hxw
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left hz)
    rw [hyw] at hT
    have hTeval : montT A (-z) z (-w) w = 4 * (A - 2) * (z * w) ^ 2 := by
      unfold montT; ring
    rw [hTeval] at hT
    have hAm2 : A - 2 ≠ 0 := by
      intro h0
      apply hA2
      have : A ^ 2 - 4 = (A + 2) * (A - 2) := by ring
      rw [this, h0, mul_zero]
    have hzw2 : (z * w) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hz hw)
    exact mul_ne_zero (mul_ne_zero h4 hAm2) hzw2 hT

/-- Over any field `κ` with `2 * (A^2 - 4) ≠ 0`, a nonzero projective point `(x, z)` never
    sends `xdblRaw A x z` to `(0, 0)`. -/
theorem xdbl_primitive_mod_maximal (A x z : κ)
    (hgood : (2 : κ) * (A ^ 2 - 4) ≠ 0) (hp : x ≠ 0 ∨ z ≠ 0) :
    (xdblRaw A x z).1 ≠ 0 ∨ (xdblRaw A x z).2 ≠ 0 := by
  by_contra hall
  push Not at hall
  rcases hall with ⟨h1, h2⟩
  unfold xdblRaw at h1 h2
  dsimp only at h1 h2
  have h2ne : (2 : κ) ≠ 0 := left_ne_zero_of_mul hgood
  have hA2 : A ^ 2 - 4 ≠ 0 := right_ne_zero_of_mul hgood
  have hsq : x ^ 2 = z ^ 2 := sub_eq_zero.mp (sq_eq_zero_of_field _ h1)
  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by decide)] at hsq
    exact hp.elim (· (sq_eq_zero_of_field _ hsq)) (· hz0)
  have h4 : (4 : κ) ≠ 0 := by
    have : (4 : κ) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxz | hneg
  · rw [hxz] at h2
    have hev : 4 * z * z * (z ^ 2 + A * z * z + z ^ 2) = 4 * (A + 2) * z ^ 4 := by ring
    rw [hev] at h2
    have hAp2 : A + 2 ≠ 0 := by
      intro h0; apply hA2
      have : A ^ 2 - 4 = (A + 2) * (A - 2) := by ring
      rw [this, h0, zero_mul]
    exact mul_ne_zero (mul_ne_zero h4 hAp2) (pow_ne_zero 4 hz) h2
  · rw [hneg] at h2
    have hev : 4 * (-z) * z * ((-z) ^ 2 + A * (-z) * z + z ^ 2) = 4 * (A - 2) * z ^ 4 := by ring
    rw [hev] at h2
    have hAm2 : A - 2 ≠ 0 := by
      intro h0; apply hA2
      have : A ^ 2 - 4 = (A + 2) * (A - 2) := by ring
      rw [this, h0, mul_zero]
    exact mul_ne_zero (mul_ne_zero h4 hAm2) (pow_ne_zero 4 hz) h2

end ResidueFieldPrimitivity

/-! ### Derived unit proportionality and exact discrete-valuation content formulas -/

/-- Abstract discrete valuation interface `(O, v, π)` on an integral domain `O` with
    residue-field quotient `O →+* κ` capturing `v(a) = 0 ↔ res a ≠ 0` and `v(π) = 1`. -/
structure LocalValuation (O κ : Type*) [CommRing O] [Field κ] where
  val : O → ℕ
  res : O →+* κ
  pi : O
  val_zero_iff : ∀ a : O, a ≠ 0 → (val a = 0 ↔ res a ≠ 0)
  val_mul : ∀ a b : O, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b
  val_pi_pow : ∀ k : ℕ, val (pi ^ k) = k
  pi_pow_ne_zero : ∀ k : ℕ, pi ^ k ≠ 0

/-- Content exponent `c(a, b) = min(v(a), v(b))` for nonzero coordinates (using a single
    coordinate's valuation when the other vanishes). -/
noncomputable def pairContent {O κ : Type*} [CommRing O] [Field κ]
    (V : LocalValuation O κ) (a b : O) : ℕ := by
  classical
  exact if a = 0 then V.val b else if b = 0 then V.val a else min (V.val a) (V.val b)

theorem pair_content_scale {O κ : Type*} [CommRing O] [Field κ] [IsDomain O]
    (V : LocalValuation O κ) (s a b : O) (hs : s ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    pairContent V (s * a) (s * b) = V.val s + pairContent V a b := by
  classical
  unfold pairContent
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    simp [mul_zero, V.val_mul s b hs hb]
  · by_cases hb : b = 0
    · subst hb
      simp [mul_zero, mul_ne_zero hs ha, ha, V.val_mul s a hs ha]
    · simp only [ha, hb, mul_ne_zero hs ha, mul_ne_zero hs hb, ↓reduceIte,
        V.val_mul s a hs ha, V.val_mul s b hs hb]
      omega

theorem pair_content_primitive {O κ : Type*} [CommRing O] [Field κ]
    (V : LocalValuation O κ) (a b : O) (hprim : V.res a ≠ 0 ∨ V.res b ≠ 0) :
    pairContent V a b = 0 := by
  classical
  unfold pairContent
  rcases hprim with ha | hb
  · have ha0 : a ≠ 0 := fun h => ha (by rw [h, map_zero])
    have hva : V.val a = 0 := (V.val_zero_iff a ha0).mpr ha
    by_cases hb0 : b = 0
    · simp [ha0, hb0, hva]
    · simp [ha0, hb0, hva]
  · have hb0 : b ≠ 0 := fun h => hb (by rw [h, map_zero])
    have hvb : V.val b = 0 := (V.val_zero_iff b hb0).mpr hb
    by_cases ha0 : a = 0
    · simp [ha0, hvb]
    · simp [ha0, hb0, hvb]

/-- **Derived** unit proportionality: if `(F, T, H) = λ · (u*d_0, u*e_0 + v_s*d_0, v_s*e_0)`
    for primitive inputs `(x0, z0)` and `(y0, w0)` with `2*(A^2 - 4)` a unit, then
    `fth_primitive_mod_maximal` forces `V.res λ ≠ 0`, i.e. `V.val λ = 0`. -/
theorem lambda_is_unit_from_primitive {O κ : Type*} [CommRing O] [Field κ]
    (V : LocalValuation O κ) (A x0 z0 y0 w0 u vs d0 e0 lam : O)
    (hgood : V.res (2 * (A ^ 2 - 4)) ≠ 0)
    (hp : V.res x0 ≠ 0 ∨ V.res z0 ≠ 0)
    (hq : V.res y0 ≠ 0 ∨ V.res w0 ≠ 0)
    (hF : montF x0 z0 y0 w0 = lam * (u * d0))
    (hT : montT A x0 z0 y0 w0 = lam * (u * e0 + vs * d0))
    (hH : montH x0 z0 y0 w0 = lam * (vs * e0)) :
    lam ≠ 0 ∧ V.val lam = 0 := by
  have hgood' : (2 : κ) * (V.res A ^ 2 - 4) ≠ 0 := by
    simpa [map_mul, map_sub, map_pow, map_ofNat] using hgood
  have hprim := fth_primitive_mod_maximal (V.res A) (V.res x0) (V.res z0) (V.res y0) (V.res w0)
    hgood' hp hq
  have hresF : V.res (montF x0 z0 y0 w0) = montF (V.res x0) (V.res z0) (V.res y0) (V.res w0) := by
    unfold montF; simp [map_pow, map_sub, map_mul]
  have hresT : V.res (montT A x0 z0 y0 w0) =
      montT (V.res A) (V.res x0) (V.res z0) (V.res y0) (V.res w0) := by
    unfold montT; simp [map_mul, map_add, map_ofNat]
  have hresH : V.res (montH x0 z0 y0 w0) = montH (V.res x0) (V.res z0) (V.res y0) (V.res w0) := by
    unfold montH; simp [map_pow, map_sub, map_mul]
  have hres_lam : V.res lam ≠ 0 := by
    intro h0
    rcases hprim with h | h | h
    · apply h; rw [← hresF, hF, map_mul, h0, zero_mul]
    · apply h; rw [← hresT, hT, map_mul, h0, zero_mul]
    · apply h; rw [← hresH, hH, map_mul, h0, zero_mul]
  have hne : lam ≠ 0 := fun h => hres_lam (by rw [h, map_zero])
  exact ⟨hne, (V.val_zero_iff lam hne).mpr hres_lam⟩

/-- Exact local content formula for unnormalized Montgomery differential addition:
    `c(R_+) = 2*c(P) + 2*c(Q) + c(D) + v(d_0 * e_0)`, with `v(λ) = 0` **derived** from
    `2 * (A^2 - 4) ∈ Oˣ` and primitivity of `P_0, Q_0`. -/
theorem content_xadd_valuation {O κ : Type*} [CommRing O] [Field κ] [IsDomain O]
    (V : LocalValuation O κ)
    (A : O) (hgood : V.res (2 * (A ^ 2 - 4)) ≠ 0)
    (cP cQ cD : ℕ) (x0 z0 y0 w0 d0 e0 u vs lam : O)
    (hp : V.res x0 ≠ 0 ∨ V.res z0 ≠ 0)
    (hq : V.res y0 ≠ 0 ∨ V.res w0 ≠ 0)
    (hS : V.res u ≠ 0 ∨ V.res vs ≠ 0)
    (hd0 : d0 ≠ 0) (he0 : e0 ≠ 0)
    (hF : montF x0 z0 y0 w0 = lam * (u * d0))
    (hT : montT A x0 z0 y0 w0 = lam * (u * e0 + vs * d0))
    (hH : montH x0 z0 y0 w0 = lam * (vs * e0)) :
    let R := xaddRaw (V.pi ^ cP * x0) (V.pi ^ cP * z0) (V.pi ^ cQ * y0) (V.pi ^ cQ * w0)
      (V.pi ^ cD * d0) (V.pi ^ cD * e0)
    pairContent V R.1 R.2 = 2 * cP + 2 * cQ + cD + V.val (d0 * e0) := by
  dsimp only
  obtain ⟨hlam_ne, hlam_val⟩ :=
    lambda_is_unit_from_primitive V A x0 z0 y0 w0 u vs d0 e0 lam hgood hp hq hF hT hH
  rw [xadd_rescale]
  have hraw : xaddRaw x0 z0 y0 w0 d0 e0 = (lam * (d0 * e0) * u, lam * (d0 * e0) * vs) := by
    unfold xaddRaw
    rw [hF, hH]
    apply Prod.ext <;> ring
  rw [hraw]
  have hS_ne : u ≠ 0 ∨ vs ≠ 0 :=
    hS.imp (fun h hu => h (by rw [hu, map_zero])) (fun h hv => h (by rw [hv, map_zero]))
  have h1 : (V.pi ^ cP * V.pi ^ cQ) ^ 2 * V.pi ^ cD * (lam * (d0 * e0) * u) =
      ((V.pi ^ cP * V.pi ^ cQ) ^ 2 * V.pi ^ cD * (lam * (d0 * e0))) * u := by ring
  have h2 : (V.pi ^ cP * V.pi ^ cQ) ^ 2 * V.pi ^ cD * (lam * (d0 * e0) * vs) =
      ((V.pi ^ cP * V.pi ^ cQ) ^ 2 * V.pi ^ cD * (lam * (d0 * e0))) * vs := by ring
  rw [h1, h2]
  have hpiP := V.pi_pow_ne_zero cP
  have hpiQ := V.pi_pow_ne_zero cQ
  have hpiD := V.pi_pow_ne_zero cD
  have hde : d0 * e0 ≠ 0 := mul_ne_zero hd0 he0
  have hcoef_ne : (V.pi ^ cP * V.pi ^ cQ) ^ 2 * V.pi ^ cD * (lam * (d0 * e0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hpiP hpiQ)) hpiD) (mul_ne_zero hlam_ne hde)
  rw [pair_content_scale V _ u vs hcoef_ne hS_ne, pair_content_primitive V u vs hS, add_zero]
  have hpow : (V.pi ^ cP * V.pi ^ cQ) ^ 2 * V.pi ^ cD = V.pi ^ (2 * cP + 2 * cQ + cD) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm cP 2, mul_comm cQ 2]
  rw [hpow, V.val_mul _ _ (V.pi_pow_ne_zero _) (mul_ne_zero hlam_ne hde),
    V.val_pi_pow, V.val_mul lam (d0 * e0) hlam_ne hde, hlam_val, zero_add]

/-- Exact local content formula for unnormalized Montgomery doubling: `c(R_2) = 4 * c(P)`. -/
theorem content_xdbl_valuation {O κ : Type*} [CommRing O] [Field κ] [IsDomain O]
    (V : LocalValuation O κ)
    (A : O) (hgood : V.res (2 * (A ^ 2 - 4)) ≠ 0)
    (cP : ℕ) (x0 z0 : O)
    (hp : V.res x0 ≠ 0 ∨ V.res z0 ≠ 0) :
    let R := xdblRaw A (V.pi ^ cP * x0) (V.pi ^ cP * z0)
    pairContent V R.1 R.2 = 4 * cP := by
  dsimp only
  rw [xdbl_rescale]
  have hgood' : (2 : κ) * (V.res A ^ 2 - 4) ≠ 0 := by
    simpa [map_mul, map_sub, map_pow, map_ofNat] using hgood
  have hprim_dbl := xdbl_primitive_mod_maximal (V.res A) (V.res x0) (V.res z0) hgood' hp
  have hres1 : V.res (xdblRaw A x0 z0).1 = (xdblRaw (V.res A) (V.res x0) (V.res z0)).1 := by
    unfold xdblRaw; simp [map_pow, map_sub]
  have hres2 : V.res (xdblRaw A x0 z0).2 = (xdblRaw (V.res A) (V.res x0) (V.res z0)).2 := by
    unfold xdblRaw; simp [map_mul, map_add, map_pow, map_ofNat]
  have hprim' : V.res (xdblRaw A x0 z0).1 ≠ 0 ∨ V.res (xdblRaw A x0 z0).2 ≠ 0 := by
    rwa [hres1, hres2]
  have hne' : (xdblRaw A x0 z0).1 ≠ 0 ∨ (xdblRaw A x0 z0).2 ≠ 0 :=
    hprim'.imp (fun h h0 => h (by rw [h0, map_zero])) (fun h h0 => h (by rw [h0, map_zero]))
  have hpow : (V.pi ^ cP) ^ 4 = V.pi ^ (4 * cP) := by rw [← pow_mul, mul_comm]
  rw [hpow, pair_content_scale V _ _ _ (V.pi_pow_ne_zero _) hne',
    pair_content_primitive V _ _ hprim', V.val_pi_pow, add_zero]

/-! ### Unnormalized addition/doubling chain DAG weight propagation -/

/-- Expression tree of unnormalized Montgomery differential additions and doublings. -/
inductive MontChain where
  | leaf (c0 : ℕ)
  | dbl (P : MontChain)
  | add (P Q D : MontChain) (localVal : ℕ)

/-- Content accumulated at the root of an unnormalized Montgomery chain. -/
def chainContent : MontChain → ℕ
  | .leaf c0 => c0
  | .dbl P => 4 * chainContent P
  | .add P Q D w => 2 * chainContent P + 2 * chainContent Q + chainContent D + w

/-- Weighted path sum from every initial leaf and internal local difference term to the root. -/
def chainWeightedSum (weight : ℕ) : MontChain → ℕ
  | .leaf c0 => weight * c0
  | .dbl P => chainWeightedSum (4 * weight) P
  | .add P Q D w =>
      chainWeightedSum (2 * weight) P +
      chainWeightedSum (2 * weight) Q +
      chainWeightedSum weight D +
      weight * w

theorem dag_weight_propagation_aux (weight : ℕ) (t : MontChain) :
    chainWeightedSum weight t = weight * chainContent t := by
  induction t generalizing weight with
  | leaf c0 => rfl
  | dbl P ih =>
    simp only [chainWeightedSum, chainContent, ih]
    ring
  | add P Q D w ihP ihQ ihD =>
    simp only [chainWeightedSum, chainContent, ihP, ihQ, ihD]
    ring

/-- Path-weight propagation law: the content at the output equals the sum of initial contents
    and local difference terms `v(d_0 e_0)`, each weighted by the product of edge weights
    `(2, 2, 1)` on `xADD` and `4` on `xDBL` along every path to the output. -/
theorem dag_weight_propagation (t : MontChain) :
    chainWeightedSum 1 t = chainContent t := by
  simpa using dag_weight_propagation_aux 1 t

end CacheBarriers
