module

public import PathFactorization.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stability under errors in the input level and relative rank. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.RealValuedLattice
open scoped NNReal Classical

section Metric
variable {E : Type*} [MetricSpace E] [RadialMetricAction E]

def units (A : Set E) : Set E := {w | w ∈ A ∧ radius w = 1}

structure Net (A : Set E) (ε : ℝ) where
  points : Finset E
  member : ∀ z ∈ points, z ∈ units A
  covers : ∀ w ∈ units A, ∃ z ∈ points, dist w z ≤ ε/10

theorem finite_probes {A : Set E} (hc : IsCompact (units A)) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Net A ε) := by
  obtain ⟨s,hs,hf,hcov⟩ := hc.finite_cover_balls (show 0 < ε/10 by positivity)
  refine ⟨⟨hf.toFinset,fun _ h => hs (hf.mem_toFinset.mp h),?_⟩⟩
  intro w hw
  obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (hcov hw)
  exact ⟨z,hf.mem_toFinset.mpr hz,(Metric.mem_ball.mp h).le⟩

def Conic (A : Set E) : Prop := ∀ w ∈ A, ∀ c : ℝ≥0, 0 < c → c • w ∈ A

theorem normalize_near [IsCompleteCAT0 E] {A : Set E} (hc : Conic A) {u w : E}
    (hu : radius u = 1) (hw : w ∈ A) (h : dist u w < 1) :
    ∃ v ∈ units A, dist u v ≤ 2 * dist u w := by
  have hd : |radius u - radius w| ≤ dist u w := abs_dist_sub_le _ _ _
  rw [hu] at hd
  have hp : 0 < radius w := by linarith [(le_abs_self _).trans hd]
  let c := (radius w).toNNReal⁻¹
  have h₁ : (c:ℝ) * radius w = 1 := by
    rw [show (c:ℝ) = (radius w)⁻¹ by simp [c,Real.coe_toNNReal _ hp.le]]
    exact inv_mul_cancel₀ hp.ne'
  have he : radius (c • w) = 1 := by rw [valuation_identity_distance_under_scaling,h₁]
  refine ⟨c • w,⟨hc _ hw _ (inv_pos.mpr (Real.toNNReal_pos.mpr hp)),he⟩,?_⟩
  have hs : dist w (c • w) ≤ |1 - radius w| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [integrable_on_eq_ioi,he,matrix_identity_cat0_geometry,matrix_eq_pow,sq_abs]
    linarith [congrArg (fun x : ℝ => x * radius w) h₁]
  linarith [dist_triangle u w (c • w)]
end Metric

theorem quadratic_cost {c d κ : ℝ} (hc : 0 < c) (hd : 0 < d) (hk : 0 ≤ κ)
    (h : c ≤ d*(1-κ/2)) : cost d * κ ≤ birth c - (cost d - 1) := by
  have hr : 0 < 1-κ/2 := pos_of_mul_pos_right (hc.trans_le h) hd.le
  have hκ : κ ≤ 2 := by linarith
  have he : (1-κ/2)^2 * (1+κ) ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg κ) (show 0 ≤ 3-κ by linarith)]
  have ht : c^2 * (1+κ) ≤ d^2 :=
    calc
      _ ≤ (d * (1-κ/2))^2 * (1+κ) := by gcongr
      _ = d^2 * ((1-κ/2)^2 * (1+κ)) := by ring
      _ ≤ d^2 := mul_le_of_le_one_right (sq_nonneg _) he
  unfold birth cost
  field_simp
  linarith

variable {ι L : Type*} [Nonempty ι] [Fintype ι] [CompleteRankLattice L]
  {v : ι → L2Filtration L} {t ε : ℝ}

def overlap (v : ι → L2Filtration L) (t b : ℝ) (z : L2Filtration L) : ℝ :=
  val (meet v t ⊓ z.step b)

def reading (v : ι → L2Filtration L) (t b : ℝ) (z : L2Filtration L) : ℝ :=
  overlap v t b z / mass v t

theorem probe_bounds (H : Reference v) (hd : 0 < depth v)
    (he : 0 < ε) (hs : ε ≤ 1) (ht : height (Fintype.card ι) ε ≤ t)
    {b : ℝ} (hb' : |b - threshold (level (mass v t)) ε| ≤ 1/4)
    {z : L2Filtration L} (hz : radius z = 1) (hl : GaussianPair (direction v) z) :
    (dist (direction v) z ≤ ε/5 → 3/4 ≤ reading v t b z) ∧
    (ε ≤ dist (direction v) z → reading v t b z ≤ 1/4) := by
  have h := cut_calibration v H hd he hs ht
  have hp : 0 < mass v t := h.measured.symm ▸ (Real.exp_pos _)
  have hu := unit_direction v hd
  obtain ⟨σ,hσ,_,hw,hr⟩ := regression hl hu hz
  have hb : conePairing (direction v) z = 1 - dist (direction v) z^2/2 := by
    rw [conePairing,hu,hz]
    ring
  have hw' := containment H.total v hd t
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb'
  unfold reading overlap
  constructor
  · intro hx
    have hm := rel_bound_enn_real hw' (z.step b)
    rw [rel,rel,marginal H.self hu,hr] at hm
    rw [le_div_iff₀ hp]
    change 3/4 * val (meet v t) ≤ val (meet v t ⊓ z.step b)
    have hv := hm.trans (near_probe h dist_nonneg hx hb hσ hw (b := b) (by linarith))
    unfold mass at hv
    linarith
  · intro hx
    rw [div_le_iff₀ hp,mul_comm]
    have hm := strict_monotone_le (inf_le_inf_left (z.step b) hw')
    rw [inf_comm,inf_comm (z.step b),hr] at hm
    exact hm.trans (by simpa [div_eq_mul_inv] using far_probe h hx hb hσ hw (b := b) (by linarith))

variable {A M : Set (L2Filtration L)} {n : ℕ} {c : ℝ}

def Accept (P : Net A ε) (f : L2Filtration L → ℝ) : Prop := ∃ z ∈ P.points, 1/2 ≤ f z

structure Trial (v : ι → L2Filtration L) (t : ℝ) (P : Net A ε)
    (f : L2Filtration L → ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1
  high : height (Fintype.card ι) ε ≤ t
  paired : ∀ z ∈ P.points, GaussianPair (direction v) z
  error : ∃ b, |b - threshold (level (mass v t)) ε| ≤ 1/4 ∧
    ∀ z ∈ P.points, |f z - reading v t b z| ≤ 3/16

variable {P : Net A ε} {f : L2Filtration L → ℝ}

theorem accepted (H : Reference v) (hd : 0 < depth v)
    (T : Trial v t P f) (h : Accept P f) : ∃ z ∈ units A, dist (direction v) z < ε := by
  obtain ⟨z,hz,ha⟩ := h
  refine ⟨z,P.member z hz,lt_of_not_ge fun he => ?_⟩
  obtain ⟨b,hb,hf⟩ := T.error
  have hi := (probe_bounds H hd T.positive T.small T.high hb
    (P.member z hz).2 (T.paired z hz)).2 he
  linarith [(abs_le.mp (hf z hz)).2]

theorem accepted_score (H : Reference v) (B : Block n A M)
    (hc : IsLUB (scores v M) c) (hp : 0 < c) (T : Trial v t P f) (h : Accept P f) :
    depth v - ε < c := by
  have hd := hp.trans_le (score_ceiling v hc)
  obtain ⟨z,hz,hε⟩ := accepted H hd T h
  refine lt_of_lt_of_le (sub_lt_sub_left hε (depth v))
    (hc.1 ⟨z,B.included hz.1,hz.2,?_⟩)
  intro i
  have he := matrix_le_dist (v i) (direction v) z
  rw [matrix_identity,matrix_identity (v i),H.unit,one_mul] at he
  linarith [direction_clears v hd i]

theorem rejected (H : Reference v) (hd : 0 < depth v)
    (T : Trial v t P f) (h : ¬Accept P f) :
    ∀ w ∈ units A, ε/10 < dist (direction v) w := by
  intro w hw
  obtain ⟨z,hz,he⟩ := P.covers w hw
  by_contra! hx
  have hh : dist (direction v) z ≤ ε/5 := by linarith [dist_triangle (direction v) w z]
  obtain ⟨b,hb,hf⟩ := T.error
  have hi := (probe_bounds H hd T.positive T.small T.high hb
    (P.member z hz).2 (T.paired z hz)).1 hh
  exact h ⟨z,hz,by linarith [(abs_le.mp (hf z hz)).1]⟩

theorem rejected_gap (H : Reference v) (B : Block n A M) (hv : ∀ i, v i ∈ A)
    (ha : Conic A) (hc : IsLUB (scores v M) c) (hp : 0 < c)
    (T : Trial v t P f) (h : ¬Accept P f) :
    cost (depth v) * (ε / 20 / lossFactor n)^2 ≤ birth c - (cost (depth v) - 1) := by
  have hd := hp.trans_le (score_ceiling v hc)
  have he := T.positive
  apply quadratic_cost hp hd (sq_nonneg _)
  apply attenuation B hv hc hd (by positivity : 0 ≤ ε/20)
  intro w hw
  refine le_of_not_gt fun hl => ?_
  obtain ⟨z,hz,hz'⟩ := normalize_near ha (unit_direction v hd) hw (by linarith [T.small])
  linarith [rejected H hd T h z hz]

theorem promised (H : Reference v) (B : Block n A M) (hv : ∀ i, v i ∈ A)
    (hc : IsLUB (scores v M) c) (hp : 0 < c)
    (T : Trial v t P f)
    (gap : direction v ∈ A ∨ ∀ z ∈ units A, ε ≤ dist (direction v) z) :
    Accept P f ↔ birth c = cost (depth v) - 1 := by
  have hd := hp.trans_le (score_ceiling v hc)
  rw [(two_clocks v H B hv hc hp (exact_rate v H hd)).2]
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := accepted H hd T h
    exact gap.resolve_right (fun hh => he.not_ge (hh z hz))
  · intro h
    by_contra hn
    have hh := rejected H hd T hn _ ⟨h,unit_direction v hd⟩
    rw [dist_self] at hh
    linarith [T.positive]

end PathFactorization
