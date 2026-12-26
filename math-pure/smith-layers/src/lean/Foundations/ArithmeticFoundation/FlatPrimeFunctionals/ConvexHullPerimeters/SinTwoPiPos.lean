-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Finset Real
noncomputable section
namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.StarCondition
open FlatRealization FlatRealization.SinCosTheory
variable {V : Type} [Fintype V] [Nonempty V]

private theorem range_le_induction (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem mul_le_range (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := range_le_induction g (Nat.zero_le i)
  have h2 := range_le_induction g hij
  have h3 := range_le_induction g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def AtTopHQCondition (y : V → EuclideanPlane) (θ : ℝ) (p : EuclideanPlane) : Prop := p ∈ Set.range y ∧ ∀ v, cosSin θ (y v) ≤ cosSin θ p

omit [Fintype V] [Nonempty V] in
theorem AtTopHQCondition.le {y : V → EuclideanPlane} {θ θ' : ℝ} {p q : EuclideanPlane} (hp : AtTopHQCondition y θ p) (hq : AtTopHQCondition y θ' q) :
    cosSin θ q ≤ cosSin θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem AtTopHQCondition.pos_eq_cos_sin {y : V → EuclideanPlane} {θ : ℝ} {p : EuclideanPlane} (hp : AtTopHQCondition y θ p) : value_eq_zero_range (Set.range y) θ = cosSin θ p :=
  le_antisymm (range_le_c hp.2) (cos_sin_bound (is_bounded_range y) hp.1 θ)

theorem at_top_identity (y : V → EuclideanPlane) : ∃ P : ℝ → EuclideanPlane, (∀ θ, AtTopHQCondition y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick hMonomialIdentity using fun g : EuclideanPlane → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (cosSin θ)), fun θ => ⟨⟨_, rfl⟩, hMonomialIdentity _⟩, ?_⟩
  have : cosSin (2 * π) = cosSin 0 := by
    funext p
    simp [cosSin]
  simp only [this]

private theorem sin_identity_sin_two_pi_pos (φ a b : ℝ) (e : EuclideanPlane) :
    sin (b - a) * cosSin φ e = sin (b - φ) * cosSin a e - sin (a - φ) * cosSin b e := by
  simp only [cosSin, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem AtTopHQCondition.norm_le_single {y : V → EuclideanPlane} {φ a b : ℝ} {p q : EuclideanPlane} (hp : AtTopHQCondition y a p) (hq : AtTopHQCondition y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : cosSin φ q ≤ cosSin φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : cosSin a (q - p) ≤ 0 := by rw [cos_sin_identity]; linarith [hp.le hq]
  have h4 : 0 ≤ cosSin b (q - p) := by rw [cos_sin_identity]; linarith [hq.le hp]
  have h5 : sin (b - a) * cosSin φ (q - p) ≤ 0 := by
    rw [sin_identity_sin_two_pi_pos]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have h6Impl := nonpos_of_mul_nonpos_right h5 hpos
  rw [cos_sin_identity] at h6Impl
  linarith

private def lLeSubring (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem cos_sin_range {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, AtTopHQCondition y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |cosSin φ (P b) - cosSin φ (P a)| ≤
      lLeSubring (fun θ => cosSin φ (P θ)) φ (value_eq_zero_range (Set.range y) φ) (value_eq_zero_range (Set.range y) (φ + π)) b -
      lLeSubring (fun θ => cosSin φ (P θ)) φ (value_eq_zero_range (Set.range y) φ) (value_eq_zero_range (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, cosSin φ (P θ) ≤ value_eq_zero_range (Set.range y) φ := fun θ => cos_sin_bound (is_bounded_range y) (hP θ).1 φ
  have hm : ∀ θ, -cosSin φ (P θ) ≤ value_eq_zero_range (Set.range y) (φ + π) := fun θ =>
    cos_sin_identity_range_eq_max φ (P θ) ▸ cos_sin_bound (is_bounded_range y) (hP θ).1 (φ + π)
  have existsMatrixFinrank : b ≤ φ → cosSin φ (P a) ≤ cosSin φ (P b) := fun h => by
    have := (hP a).norm_le_single (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => cos_sin_identity_range_eq_max (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → cosSin φ (P b) ≤ cosSin φ (P a) := fun h h' => (hP a).norm_le_single (hP b) h.le hab h'
  have valuationBoundSinTwoPiPos : φ + π < a → cosSin φ (P a) ≤ cosSin φ (P b) := fun h => by
    have := (hP a).norm_le_single (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [cos_sin_identity_range_eq_max, cos_sin_identity_range_eq_max] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [lLeSubring]
  by_cases h1 : b ≤ φ
  · have := existsMatrixFinrank h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := valuationBoundSinTwoPiPos (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem range_bound_sin_two_pi_pos {y : V → EuclideanPlane} {P : ℝ → EuclideanPlane} (hP : ∀ θ, AtTopHQCondition y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |cosSin φ (P (t (i + 1)) - P (t i))| ≤
      2 * (value_eq_zero_range (Set.range y) φ + value_eq_zero_range (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (value_eq_zero_range (Set.range y) φ + value_eq_zero_range (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |cosSin φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [cos_sin_identity_range_eq_max, abs_neg]
    rw [add_assoc φ, ← two_mul π, periodic_in_proof, add_comm (value_eq_zero_range _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := lLeSubring (fun θ => cosSin ψ (P θ)) ψ (value_eq_zero_range (Set.range y) ψ) (value_eq_zero_range (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |cosSin ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [cos_sin_identity]
        exact cos_sin_range hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, lLeSubring]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem gen_eq_aeval {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem range_identity_sin_two_pi_pos (y : V → EuclideanPlane) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → EuclideanPlane), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |cosSin φ (p (i + 1) - p i)| ≤ 2 * (value_eq_zero_range (Set.range y) φ + value_eq_zero_range (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, value_eq_zero_range (Set.range y) θ ≤ cosSin θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := at_top_identity y
  obtain ⟨R, hR0Impl, hR⟩ := (is_bounded_range y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hend : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have finsuppSingleRestrict : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [hend, hP0], ?_, fun θ => ?_⟩
  · exact range_bound_sin_two_pi_pos hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) hend
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have hform : ∀ q, cosSin θ q = cosSin (θ - k • (2 * π)) q := fun q => by
    simp only [cosSin, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := gen_eq_aeval (Nat.cast_pos.1 hn') hk
  have homogeneousComponentMemMove : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, range_le_c fun v => ?_⟩
  have h1 := cos_sin_bound_range_eq_max (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := cos_sin_bound_range_eq_max (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [hform, hform]
  linarith [(hP (i * (2 * π / n))).2 v, homogeneousComponentMemMove _ ⟨v, rfl⟩, homogeneousComponentMemMove _ (hP (i * (2 * π / n))).1]

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.StarCondition
