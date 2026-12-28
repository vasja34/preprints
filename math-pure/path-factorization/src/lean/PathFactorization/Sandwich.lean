module

public import PathFactorization.Containment
public import PathFactorization.Normal
public import ArithmeticFoundation.GaussianModels.CentralLimitModels.PowEqMatrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Use only a marginal of the nearest direction and separate regressions against it. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.RealValuedLattice
open MeasureTheory Set

variable {L : Type*} [CompleteRankLattice L] {u z : L2Filtration L}

def GaussianPair (u z : L2Filtration L) : Prop := ∃ p q r,
    ∀ a b, val (u.step a ⊓ z.step b) = bivariateGaussianTail p q r a b

theorem regression (h : GaussianPair u z) (hu : radius u = 1) (hz : radius z = 1) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ σ ≤ dist u z ∧
      ∀ a b, val (u.step a ⊓ z.step b) = joint (conePairing u z) σ a b := by
  obtain ⟨p,q,r,hl⟩ := h
  obtain ⟨e,f,g⟩ := L2Filtration.pow_eq_matrix_central_limit_models hl
  rw [hu] at e
  rw [hz] at g
  have hβ : conePairing u z ^ 2 + r^2 = 1 := by rw [f,mul_pow,← e]; linarith
  refine ⟨|r|, abs_nonneg _,?_,?_,fun a b => (hl _ _).trans
    (law_linear_combination_eq e.symm (by rw [one_mul, f]) ?_ a b)⟩
  · apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    nlinarith
  · apply le_of_sq_le_sq _ dist_nonneg
    rw [sq_abs]
    have he : conePairing u z = 1 - dist u z ^ 2 / 2 := by
      rw [conePairing,hu,hz]
      ring
    nlinarith [sq_nonneg (1 - conePairing u z)]
  · rw [sq_abs,hβ,← g]
    norm_num

theorem marginal (h : GaussianPair u u) (hu : radius u = 1) (a : ℝ) :
    val (u.step a) = Q a := by
  obtain ⟨σ,hs,_,hσ,he⟩ := regression h hu hu
  specialize he a a
  rw [dist_self] at hσ
  have hβ : conePairing u u = 1 := by rw [conePairing,hu,dist_self]; norm_num
  rw [inf_idem,hβ,le_antisymm hσ hs] at he
  rw [he, joint, bivariateGaussianTail]
  have eq : {z : ℝ × ℝ | a ≤ 1 * z.1 ∧ a ≤ 1 * z.1 + 0 * z.2} = Ici a ×ˢ univ := by
    ext
    simp
  rw [eq, measureReal_prod_prod]
  simp [Q,normal]

variable {ι : Type*} [Nonempty ι] (v : ι → L2Filtration L)

def mass (t : ℝ) := val (meet v t)

structure Reference : Prop where
  unit : ∀ i, radius (v i) = 1
  total : totalRank L = 1
  self : GaussianPair (direction v) (direction v)
  paired : ∀ i, GaussianPair (direction v) (v i)

theorem mass_upper (H : Reference v) (hd : 0 < depth v) (t : ℝ) :
    mass v t ≤ Q (t / depth v) :=
  (strict_monotone_le (containment H.total v hd t)).trans_eq
    (marginal H.self (unit_direction v hd) _)

theorem depth_le_one (h : ∀ i, radius (v i) = 1) (hd : 0 < depth v) : depth v ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hm := matrix_le_mul (direction v) (v i)
  rw [unit_direction v hd,h i,one_mul] at hm
  exact (direction_clears v hd i).trans ((le_abs_self _).trans hm)

theorem loss_at_margin (H : Reference v) (hd : 0 < depth v) {t q : ℝ}
    (ht : 0 ≤ t) (hq : 0 ≤ q) (i : ι) :
    rel ((direction v).step ((t+q)/depth v)) ((v i).step t) ≤ Q ((t+q)/depth v) * Q q := by
  have hu := unit_direction v hd
  obtain ⟨σ,hσ,hs,_,he⟩ := regression (H.paired i) hu (H.unit i)
  let x := (t+q)/depth v
  have hx : 0 ≤ x := div_nonneg (add_nonneg ht hq) hd.le
  have ht' : {z : ℝ × ℝ | x ≤ 1*z.1 ∧ t ≤ conePairing (direction v) (v i)*z.1 + σ*z.2} ⊆
      Ici x ×ˢ univ := fun _ h => ⟨by simpa using h.1,trivial⟩
  have hm : MeasurableSet {z : ℝ × ℝ | x ≤ 1*z.1 ∧ t ≤ conePairing (direction v) (v i)*z.1 + σ*z.2} :=
    (measurableSet_le (measurable_const (a:=x))
      (show Measurable (fun z : ℝ × ℝ => 1 * z.1) by fun_prop)).inter
      (measurableSet_le (measurable_const (a:=t))
        (show Measurable (fun z : ℝ × ℝ => conePairing (direction v) (v i)*z.1 + σ*z.2) by fun_prop))
  have hb : (Ici x ×ˢ univ) \ {z : ℝ × ℝ | x ≤ 1*z.1 ∧
      t ≤ conePairing (direction v) (v i)*z.1 + σ*z.2} ⊆ Ici x ×ˢ Iic (-q) := by
    intro z hz
    have hxz : x ≤ z.1 := hz.1.1
    refine ⟨hxz,le_of_not_gt fun hw => hz.2 ⟨by simpa using hxz,?_⟩⟩
    have hp : depth v * x = t+q := mul_div_cancel₀ _ hd.ne'
    have hb := mul_le_mul (direction_clears v hd i) hxz hx (hd.le.trans (direction_clears v hd i))
    linarith [mul_le_mul_of_nonneg_left (show -q ≤ z.2 from hw.le) hσ,
      mul_le_mul_of_nonneg_right hs hq]
  have hl := measureReal_mono (μ := normal.prod normal) hb
  rw [measureReal_sdiff ht' hm,measureReal_prod_prod,measureReal_prod_prod,opposite_tail] at hl
  rw [rel,marginal H.self hu,he]
  simpa [Q,joint,bivariateGaussianTail,x] using hl
variable [Fintype ι]

def margin (m : ℕ) : ℝ := √(2 * Real.log (2 * m))

theorem margin_valid {m : ℕ} (hm : 0 < m) : (m:ℝ) * Q (margin m) ≤ 1/2 := by
  have h₀ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 0 < (m:ℝ) := by linarith
  have h₂ : 0 ≤ Real.log (2 * (m:ℝ)) := Real.log_nonneg (by linarith)
  apply (mul_le_mul_of_nonneg_left (normal_upper (Real.sqrt_nonneg _)) h₁.le).trans
  rw [Real.sq_sqrt (by positivity), show -(2 * Real.log (2 * (m:ℝ))) / 2 =
    -Real.log (2 * (m:ℝ)) by ring, Real.exp_neg, Real.exp_log (by positivity)]
  exact le_of_eq (by field_simp)

theorem mass_lower (H : Reference v) (hd : 0 < depth v) {t : ℝ} (ht : 0 ≤ t) :
    Q ((t+margin (Fintype.card ι))/depth v)/2 ≤ mass v t := by
  let q := margin (Fintype.card ι)
  let x := (t+q)/depth v
  have hr := (meet_loss ((direction v).step x) v t).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => loss_at_margin v H hd ht
      (show 0 ≤ q from Real.sqrt_nonneg _) i))
  rw [marginal H.self (unit_direction v hd), Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hr
  change Q x/2 ≤ val (meet v t)
  have hq := margin_valid (Fintype.card_pos (α := ι))
  have he : 0 ≤ Q x := measureReal_nonneg
  change Q x - val (meet v t) ≤ (Fintype.card ι : ℝ) * (Q x * Q q) at hr
  change (Fintype.card ι : ℝ) * Q q ≤ 1/2 at hq
  linarith [mul_le_mul_of_nonneg_left hq he]
end PathFactorization
