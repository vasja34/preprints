-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.CutAndInteriorCoordinatesLe
public import ArithmeticFoundation.TensorValuations.LiouvilleFlats.EuclideanSpaceSingle
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.HuvNeOfMemOfNotMem
import ArithmeticFoundation.TensorValuations.LiouvilleFlats.AccCard

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def TensorValuation.AtTopExpCondition {P : Type} (F : TensorValuation P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * tensorPower l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (labelledTensor D y) ≤ s * l

private theorem cut_and_interior_coordinates_restrict (Q : Type) [DecidableEq Q] (l : ℕ) : tensorPower l (cutAndInteriorCoordinates Q) = cutAndInteriorCoordinates (Fin l → Q) := by
  funext z
  simp only [tensorPower, cutAndInteriorCoordinates, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem cut_and_interior_coordinates_le_s (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.MemUnivCondition → ∀ s : ℝ,
      F.CondSuccCondition (cutAndInteriorCoordinates Q) euclideanSpaceSingle (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := cut_and_interior_coordinates_le K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, hmodImpl⟩ := F.exists_flat_comap_submodule (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : EuclideanPlane => !₂[0, -3] + (8 : ℝ) • p) ∘ euclideanSpaceSingleTargetPush = euclideanSpaceSingle := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [euclideanSpaceSingleTargetPush, euclideanSpaceSingle, hi, hl]
  have hvalImpl := hG (labelledTensor D euclideanSpaceSingleTargetPush)
  rw [TensorValuation.comap_submodule_identity_comap_submodule, hpos] at hvalImpl
  have := hq₀ Q hQ G (hmodImpl _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem cut_and_interior_coordinates_pos (F : Flat) (pos : Λ → EuclideanPlane) (e : WeierstrassCurveSubmodule → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (hJImpl : (J : ℝ) ≤ Real.exp (η * l))
    (h : SignTypeCardCondition (1 / 2) acc J (tensorPower l (push e (cutAndInteriorCoordinates Q))) (tensorPower l (tensorKroneckerProduct x b)))
    (ha : ∀ θ, F.CondSuccCondition (tensorPower l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.CondSuccCondition (cutAndInteriorCoordinates (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (labelledTensor b pos) + F.g pos * η) * l) := by
  have hcard := IntegralAccTheory.exp_bound_acc_card hX hY l
  have differentiableOnEqExp : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | hJ0Impl
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 hJ0Impl)).2 hJImpl
  have hValueNonnegRestrict : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := TensorValuation.CondSuccCondition.acc_card_liouville_flats h fun θ => (ha θ).of_isomorphic_equiv_of_isomorphic hb hb'
  have h2 := h1.intermediate_field_gt (S := push e (cutAndInteriorCoordinates (Fin l → Q))) (fun _ w i setoidInProof => w setoidInProof i) fun z => by
    rw [← cut_and_interior_coordinates_restrict]
    rfl
  refine (h2.fill_push e fun _ _ => Classical.arbitrary Q).mono ?_ (hValueNonnegRestrict H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (hValueNonnegRestrict (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left differentiableOnEqExp (F.value_nonneg_label_space_geometry pos)]

theorem Flat.subst (F : Flat) (hF : F.MemUnivCondition) (pos : Λ → EuclideanPlane) (e : WeierstrassCurveSubmodule → Λ) (he : ∀ l, pos (e l) = euclideanSpaceSingle l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : MemExpCondition MemConstMaxMaxData.memUniv (push e (cutAndInteriorCoordinates Q)) (tensorKroneckerProduct x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.AtTopExpCondition x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (labelledTensor b pos) := by
  have hQ2Impl : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have hLogIdentityPostForallTrueLeft : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos hQ2Impl
  have hg := F.value_nonneg_label_space_geometry pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (labelledTensor b pos) + F.g pos * η := fun η hη existsCongr => by
    obtain ⟨q₀, hq₀⟩ := cut_and_interior_coordinates_le_s (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, hl2Impl, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, hJImpl, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have hLogEqLogNonneg : (2 : ℝ) ≤ l := by exact_mod_cast hl2Impl
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have valuationAlgebraMapConvexHullLeSum := cut_and_interior_coordinates_pos F pos e hb hX hY hb' hη.le hJImpl hrel hl
    rw [show pos ∘ e = euclideanSpaceSingle from funext he] at valuationAlgebraMapConvexHullLeSum
    have hmainImpl := hq₀ (Fin l → Q) ?_ F hF _ (valuationAlgebraMapConvexHullLeSum.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at hmainImpl
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have hExpBoundRestrict : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [hExpBoundRestrict (-(7 * B + 1)) (by linarith), hExpBoundRestrict (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ hLogIdentityPostForallTrueLeft, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem a_le_mul (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.HasSAdicApproximations.max_in_proof_restrict {F : Flat} {x : LabelledTensor EuclideanPlane} {S : Finset ℕ} {s H c : ℝ}
    (h : F.HasSAdicApproximations x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.AtTopExpCondition x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((a_le_mul (Real.log #S) hε).and
    (a_le_mul (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, hprodImpl⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := TensorValuation.CondSuccCondition.log_in_proof_huv_ne_of_mem_of_not_mem (F := F.toTensorValuation) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' hNeInProof => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') hNeInProof) (hx.finrank_eq_submodule m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using hprodImpl z

theorem TensorValuation.AtTopExpCondition.restrict_impl {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.AtTopExpCondition x y s H c) (A : ∀ v, Finset (X v)) :
    F.AtTopExpCondition (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => TensorValuation.CondSuccCondition.intermediate_field_gt (hl θ) (fun _ w i => w i) fun _ => rfl

theorem TensorValuation.AtTopExpCondition.move {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.AtTopExpCondition x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.AtTopExpCondition x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (TensorValuation.CondSuccCondition.move (hl θ) (IntegralAccTheory.mul_bound_in_proof_acc_card hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem TensorValuation.AtTopExpCondition.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : TensorValuation P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.AtTopExpCondition x (y ∘ f) s H c) :
    F.AtTopExpCondition (ArithmeticProofFramework.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => TensorValuation.CondSuccCondition.z_x_condition_y f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem TensorValuation.AtTopExpCondition.finrank_eq_submodule {P : Type} {F : TensorValuation P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.AtTopExpCondition x y s H c) {ϱ : ℕ} (hLamBoundBound : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.AtTopExpCondition (ArithmeticProofFramework.tensorPower ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := IntegralAccTheory.exp_nonneg_acc_card x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (labelledTensor x y)) with hK
  obtain ⟨L₀, hnGe⟩ := eventually_atTop.1 (a_le_mul K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, valuationAlgebraMapConvexHullLeSum⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, hMLeRRestrict⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m hLamBoundBound
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro hMLeRRestrict)) hLamBoundBound
  have hKLeL := hnGe l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast hMLeRRestrict)
  have hF := F.value_nonneg_labelled_tensor (labelledTensor x y)
  have hNormLeK : r * (|s| + |H| + |c| + A + F.val (labelledTensor x y)) ≤ K := by
    rw [hK]
    gcongr
  have hpad : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (labelledTensor x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (hNormLeK.trans hKLeL)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (TensorValuation.CondSuccCondition.mv_polynomial_identity_sign_type_acc (valuationAlgebraMapConvexHullLeSum θ) hx hxA hMLeRRestrict).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hpad (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hpad (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [hpad (-s + F.val (labelledTensor x y)) (by linarith [neg_le_abs s])]

end ArithmeticProofFramework
