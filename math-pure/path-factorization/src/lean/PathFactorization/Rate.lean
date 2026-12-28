module

public import PathFactorization.Sandwich
public import PathFactorization.Rigidity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact rates and the equality decision in score and lifetime coordinates. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Filter Topology

def level (p : ℝ) : ℝ := √(-2 * Real.log p)

def rate (p t : ℝ) : ℝ := -2 * Real.log p / t^2

def cost (d : ℝ) : ℝ := 1/d^2

def birth (c : ℝ) : ℝ := cost c - 1

theorem sixfold {y : ℝ} (hy : 4 ≤ y) :
    Real.exp (-(y+2)^2 / 2) ≤ Real.exp (-(y+1)^2 / 2) / 3 / 2 := by
  have h : 6 ≤ Real.exp (-(y+1)^2 / 2 - (-(y+2)^2 / 2)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
  linarith

theorem calibrate {x y p : ℝ} (hx : 4 ≤ x) (hy : x ≤ y)
    (hl : Q y / 2 ≤ p) (hu : p ≤ Q x) :
    0 < p ∧ x ≤ level p ∧ level p ≤ y + 2 ∧ p = Real.exp (-(level p)^2 / 2) := by
  have hx' : 0 ≤ x := by linarith
  have hl' := (sixfold (hx.trans hy)).trans
    ((div_le_div_of_nonneg_right (normal_lower (hx'.trans hy)) (by norm_num : (0:ℝ) ≤ 2)).trans hl)
  have hp := (Real.exp_pos _).trans_le hl'
  have hm := Real.log_le_log hp (hu.trans (normal_upper hx'))
  have hn := Real.log_le_log (Real.exp_pos _) hl'
  rw [Real.log_exp] at hm hn
  have hs : x ^ 2 ≤ -2 * Real.log p := by linarith
  refine ⟨hp,Real.le_sqrt_of_sq_le hs,Real.sqrt_le_iff.mpr ⟨by linarith,by linarith⟩,?_⟩
  unfold level
  rw [Real.sq_sqrt ((sq_nonneg _).trans hs),show -(-2*Real.log p)/2 = Real.log p by ring,
    Real.exp_log hp]

variable {ι L : Type*} [Nonempty ι] [Fintype ι] [CompleteRankLattice L]
    (v : ι → L2Filtration L)

def offset (m : ℕ) (d : ℝ) := margin m/d + 2

theorem observed (H : Reference v) (hd : 0 < depth v) {t : ℝ} (ht : 4 ≤ t) :
    0 < mass v t ∧ t / depth v ≤ level (mass v t) ∧
    level (mass v t) ≤ t / depth v + offset (Fintype.card ι) (depth v) ∧
    mass v t = Real.exp (-(level (mass v t))^2 / 2) := by
  have hs : 0 ≤ t := by linarith
  have hx := le_div_self hs hd (depth_le_one v H.unit hd)
  have hq := show 0 ≤ margin (Fintype.card ι) from Real.sqrt_nonneg _
  have he := calibrate (ht.trans hx) (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right hq) hd.le) (mass_lower v H hd hs) (mass_upper v H hd t)
  rw [add_div, add_assoc] at he
  exact he

theorem rate_envelope (H : Reference v) (hd : 0 < depth v) {t : ℝ} (ht : 4 ≤ t) :
    cost (depth v) ≤ rate (mass v t) t ∧
    rate (mass v t) t ≤ (1/depth v + offset (Fintype.card ι) (depth v)/t)^2 := by
  have ht' : 0 < t := by linarith
  obtain ⟨_,hl,hu,he⟩ := observed v H hd ht
  have ha : 0 ≤ t / depth v := by positivity
  have heq : rate (mass v t) t = (level (mass v t)/t)^2 := by
    unfold rate
    conv_lhs => rw [he,Real.log_exp]
    ring
  rw [heq]
  constructor
  · rw [cost, ← one_pow 2 (M := ℝ), ← div_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ ht']
    simpa only [div_mul_eq_mul_div,one_mul] using hl
  · apply pow_le_pow_left₀ (by unfold level; positivity)
    rw [div_le_iff₀ ht', add_mul, div_mul_cancel₀ _ ht'.ne']
    simpa only [div_mul_eq_mul_div,one_mul] using hu

theorem exact_rate (H : Reference v) (hd : 0 < depth v) :
    Tendsto (fun t => rate (mass v t) t) atTop (𝓝 (cost (depth v))) := by
  have ht : Tendsto (fun t : ℝ => offset (Fintype.card ι) (depth v)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi := ((tendsto_const_nhds (x := 1/depth v)).add ht).pow 2
  rw [add_zero,div_pow,one_pow] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · exact (eventually_ge_atTop 4).mono fun _ ht' => (rate_envelope v H hd ht').1
  · exact (eventually_ge_atTop 4).mono fun _ ht' => (rate_envelope v H hd ht').2

theorem cost_order {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    cost d ≤ cost c ↔ c ≤ d := by
  rw [cost,cost,one_div_le_one_div (by positivity) (by positivity)]
  exact ⟨fun h => le_of_sq_le_sq h hd.le,fun h => pow_le_pow_left₀ hc.le h 2⟩

omit [Fintype ι] in
theorem score_ceiling {marks : Set (L2Filtration L)} {c : ℝ}
    (hc : IsLUB (scores v marks) c) : c ≤ depth v := by
  refine hc.2 ?_
  rintro a ⟨z,_,hz,ha⟩
  exact ambient_bound v hz ha

theorem two_clocks {marks original : Set (L2Filtration L)} {c R : ℝ} {n : ℕ}
    (H : Reference v) (B : Block n original marks) (hv : ∀ i, v i ∈ original)
    (hc : IsLUB (scores v marks) c) (hp : 0 < c)
    (hR : Tendsto (fun t => rate (mass v t) t) atTop (𝓝 R)) :
    R - 1 ≤ birth c ∧ (birth c = R - 1 ↔ direction v ∈ original) := by
  have hs := score_ceiling v hc
  have hd := hp.trans_le hs
  have hl := tendsto_nhds_unique hR (exact_rate v H hd)
  rw [hl,birth,sub_left_inj,← exact_factorization B hv hc hd]
  refine ⟨sub_le_sub_right ((cost_order hp hd).mpr hs) _,?_,fun h => by rw [h]⟩
  exact fun h => le_antisymm hs ((cost_order hd hp).mp h.le)
end PathFactorization
