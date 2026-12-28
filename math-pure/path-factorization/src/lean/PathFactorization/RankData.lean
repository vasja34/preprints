module

public import PathFactorization.Decision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare observed masses directly. The true denominator never enters the decision rule. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction

theorem log_precision {p q : ℝ} (hp : 0 < p) (h : |q-p| ≤ p/8) :
    |Real.log q - Real.log p| ≤ 1/7 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hq : 0 < q := by linarith
  have hu := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hq.ne' hp.ne'] at hu
  rw [Real.log_div hp.ne' hq.ne'] at hl
  have he : p/q ≤ 8/7 := (div_le_iff₀ hq).mpr (by linarith)
  have hf : q/p ≤ 9/8 := (div_le_iff₀ hp).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem root_precision {p q : ℝ} (hp : 0 < p) (h : |q-p| ≤ p/8)
    (ha : 64 ≤ level p) : |level q - level p| ≤ 1/224 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (log_precision hp h)
  have h₁ : 0 ≤ -2 * Real.log p := by
    by_contra! hs
    have hz := Real.sqrt_eq_zero_of_nonpos hs.le
    unfold level at ha
    linarith
  have he : level p ^ 2 = -2 * Real.log p := Real.sq_sqrt h₁
  have h₂ : 0 ≤ -2 * Real.log q := by nlinarith
  have hf : level q ^ 2 = -2 * Real.log q := Real.sq_sqrt h₂
  have hg : 64 ≤ level q + level p := by
    linarith [show 0 ≤ level q from Real.sqrt_nonneg _]
  rw [abs_le]
  constructor
  · by_contra! ht
    nlinarith [mul_lt_mul_of_pos_right ht (show 0 < level q + level p by linarith)]
  · by_contra! ht
    nlinarith [mul_lt_mul_of_pos_right ht (show 0 < level q + level p by linarith)]

theorem threshold_precision {ε p q b : ℝ} (he : 0 < ε) (hs : ε ≤ 1)
    (hp : 0 < p) (h : |q-p| ≤ p/8) (ha : 64 ≤ level p)
    (hb : |b-threshold (level q) ε| ≤ 1/8) :
    |b-threshold (level p) ε| ≤ 1/4 := by
  have ht := root_precision hp h ha
  have hd := abs_sub_le b (threshold (level q) ε) (threshold (level p) ε)
  unfold threshold at *
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ 1-ε^2/8 by nlinarith)] at hd
  nlinarith [mul_nonneg (abs_nonneg (level q - level p)) (sq_nonneg ε)]

variable {ι L : Type*} [Nonempty ι] [Fintype ι] [CompleteRankLattice L]
  {v : ι → L2Filtration L} {t ε : ℝ} {A M : Set (L2Filtration L)} {n : ℕ} {c : ℝ}
  {P : Net A ε} {p b : ℝ} {y : L2Filtration L → ℝ}

structure Measurements (v : ι → L2Filtration L) (t : ℝ) (P : Net A ε)
    (p b : ℝ) (y : L2Filtration L → ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1
  high : height (Fintype.card ι) ε ≤ t
  reference : |p - mass v t| ≤ mass v t/8
  level_error : |b - threshold (level p) ε| ≤ 1/8
  rank_error : ∀ z ∈ P.points, |y z - overlap v t b z| ≤ mass v t/8

def detected (P : Net A ε) (p : ℝ) (y : L2Filtration L → ℝ) : Prop :=
  ∃ z ∈ P.points, p ≤ 2*y z

theorem measurements_trial (H : Reference v) (hd : 0 < depth v)
    (G : ∀ z ∈ P.points, GaussianPair (direction v) z) (D : Measurements v t P p b y) :
    ∃ f, Trial v t P f ∧ (detected P p y ↔ Accept P f) := by
  have h := cut_calibration v H hd D.positive D.small D.high
  have hp : 0 < mass v t := h.measured.symm ▸ (Real.exp_pos _)
  let f := fun z => 1/2 + (y z - p/2) / mass v t
  refine ⟨f,⟨D.positive,D.small,D.high,G,b,threshold_precision D.positive D.small hp
    D.reference (h.high.trans h.left) D.level_error,?_⟩,?_⟩
  · intro z hz
    obtain ⟨hq,hq'⟩ := abs_le.mp D.reference
    obtain ⟨hy,hy'⟩ := abs_le.mp (D.rank_error z hz)
    unfold f reading
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  · unfold Accept detected
    refine exists_congr fun z => and_congr_right fun _ => ?_
    unfold f
    constructor <;> intro h' <;> field_simp at * <;> linarith

theorem robust_test (H : Reference v) (B : Block n A M) (hv : ∀ i, v i ∈ A)
    (hc : IsLUB (scores v M) c) (hp : 0 < c)
    (G : ∀ z ∈ P.points, GaussianPair (direction v) z) (D : Measurements v t P p b y)
    (gap : direction v ∈ A ∨ ∀ z ∈ units A, ε ≤ dist (direction v) z) :
    detected P p y ↔ birth c = cost (depth v) - 1 := by
  obtain ⟨f,T,hf⟩ := measurements_trial H (hp.trans_le (score_ceiling v hc)) G D
  exact hf.trans (promised H B hv hc hp T gap)
end PathFactorization
