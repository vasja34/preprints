import SymplecticTomography.Coordinates

/-! A zero-level intersection records a signed correlation. Analyticity is
needed for the correlation representative only, even at proportional labels. -/
noncomputable section
open Matrix Set Filter Topology Real
open scoped Matrix.Norms.Operator

namespace SymplecticTomography

theorem sqrt_analytic {t : ℝ} (h : 0 < t) : AnalyticAt ℝ Real.sqrt t := by
  have he : AnalyticAt ℝ (fun x => Real.exp (Real.log x / 2)) t :=
    ((analyticAt_log h).div analyticAt_const (by norm_num : (2 : ℝ) ≠ 0)).rexp
  apply he.congr
  filter_upwards [lt_mem_nhds h] with x hx
  rw [← Real.log_sqrt hx.le, Real.exp_log (Real.sqrt_pos.mpr hx)]

def sector (c : ℝ) := (π - Real.arccos c) / (2 * π)
def unsector (m : ℝ) := -Real.cos (2 * π * m)

theorem sector_left {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : unsector (sector c) = c := by
  have hp := Real.pi_pos
  rw [unsector, sector, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0),
    Real.cos_pi_sub, Real.cos_arccos hc.1 hc.2, neg_neg]

theorem sector_open {c : ℝ} (hc : c ∈ Ioo (-1 : ℝ) 1) :
    sector c ∈ Ioo (0 : ℝ) (1/2) := by
  have hp := Real.pi_pos
  refine ⟨div_pos (sub_pos.mpr (Real.arccos_lt_pi.mpr hc.1)) (by positivity),
    (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) * π)).mpr ?_⟩
  linarith [Real.arccos_pos.mpr hc.2]

theorem sector_right {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) (1/2)) : sector (unsector m) = m := by
  have hp := Real.pi_pos
  have h₁ : 0 < 2 * π * m := mul_pos (by positivity) hm.1
  have h₂ : 2 * π * m < π := by nlinarith [mul_lt_mul_of_pos_left hm.2 hp]
  rw [sector, unsector, Real.arccos_neg, Real.arccos_cos h₁.le h₂.le,
    sub_sub_cancel, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * π ≠ 0)]

variable {ι : Type} [Fintype ι] {A B : Sq ι} {x y : Vec ι}

def lengthOf (A : Sq ι) (x : Vec ι) := Real.sqrt (energy x A)

def corr (x y : Vec ι) (A : Sq ι) :=
  pair A x y / (lengthOf A x * lengthOf A y)

def overlap (x y : Vec ι) (A : Sq ι) :=
  if x = 0 then (if y = 0 then (1 : ℝ) else 1/2)
  else if y = 0 then 1/2 else sector (corr x y A)

theorem length_pos (ha : A.PosDef) (hx : x ≠ 0) : 0 < lengthOf A x :=
  Real.sqrt_pos.mpr (pair_pos ha hx)

theorem length_sq (ha : A.PosDef) (x : Vec ι) : lengthOf A x ^ 2 = energy x A :=
  Real.sq_sqrt (pair_nonneg ha x)

theorem length_scale (ha : A.PosDef) (x : Vec ι) {t : ℝ} (ht : 0 < t) :
    lengthOf A (t • x) = t * lengthOf A x := by
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht.le (Real.sqrt_nonneg _))).mp ?_
  change lengthOf A (t • x) ^ 2 = (t * lengthOf A x)^2
  rw [length_sq ha, mul_pow, length_sq ha, energy, pair_smul_l, pair_smul_r, energy]
  ring

theorem corr_scale (ha : A.PosDef) (x y : Vec ι) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    corr (t • x) (s • y) A = corr x y A := by
  rw [corr, pair_smul_l, pair_smul_r, length_scale ha _ ht, length_scale ha _ hs, corr,
      ← mul_assoc, mul_mul_mul_comm t _ s _, mul_div_mul_left _ _ (mul_pos ht hs).ne']

theorem corr_analytic (ha : A.PosDef) (x y : Vec ι) : AnalyticAt ℝ (corr x y) A := by
  by_cases hx : x = 0
  · subst x
    unfold corr
    simpa [pair] using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := A))
  by_cases hy : y = 0
  · subst y
    unfold corr
    simpa [pair] using (analyticAt_const (𝕜 := ℝ) (v := (0 : ℝ)) (x := A))
  have h₁ := (sqrt_analytic (pair_pos ha hx)).comp (f := energy x) (analytic_energy x A)
  have h₂ := (sqrt_analytic (pair_pos ha hy)).comp (f := energy y) (analytic_energy y A)
  exact (analytic_pair x y A).div (h₁.fun_mul h₂) (mul_pos (length_pos ha hx) (length_pos ha hy)).ne'

theorem gram_identity (ha : A.PosDef) (x y : Vec ι) :
    let z := energy x A • y - pair A x y • x
    pair A z z = energy x A * (energy x A * energy y A - pair A x y ^ 2) := by
  simp only [energy, pair_sub_l, pair_sub_r, pair_smul_l, pair_smul_r,
    pair_comm (symmetric ha) y x]
  ring

theorem corr_mem (ha : A.PosDef) (hx : x ≠ 0) (hy : y ≠ 0) :
    corr x y A ∈ Icc (-1 : ℝ) 1 := by
  have hn := pair_nonneg ha (energy x A • y - pair A x y • x)
  rw [gram_identity ha] at hn
  have hp : 0 < energy x A := pair_pos ha hx
  have ht := nonneg_of_mul_nonneg_right hn hp
  have hs : pair A x y ^ 2 ≤ (lengthOf A x * lengthOf A y)^2 := by
    rw [mul_pow, length_sq ha x, length_sq ha y]
    exact sub_nonneg.mp ht
  have hd := mul_pos (length_pos ha hx) (length_pos ha hy)
  rw [corr, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith

theorem corr_strict (ha : A.PosDef) (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : energy x A • y - pair A x y • x ≠ 0) :
    corr x y A ∈ Ioo (-1 : ℝ) 1 := by
  have hn := pair_pos ha hne
  rw [gram_identity ha] at hn
  have hp : 0 < energy x A := pair_pos ha hx
  have ht := pos_of_mul_pos_right hn hp.le
  have hs : pair A x y ^ 2 < (lengthOf A x * lengthOf A y)^2 := by
    rw [mul_pow, length_sq ha x, length_sq ha y]
    exact sub_pos.mp ht
  have hd := mul_pos (length_pos ha hx) (length_pos ha hy)
  rw [corr, mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor <;> nlinarith

theorem overlap_eq (ha : A.PosDef) (hb : B.PosDef) (hx : x ≠ 0) (hy : y ≠ 0) :
    overlap x y A = overlap x y B ↔ corr x y A = corr x y B := by
  simp only [overlap, ite_eq_right hx, ite_eq_right hy]
  refine ⟨fun h => ?_, congrArg sector⟩
  simpa only [sector_left (corr_mem ha hx hy), sector_left (corr_mem hb hx hy)]
    using congrArg unsector h

variable [DecidableEq ι]

theorem axis_corr_strict (ha : A.PosDef) {i j : ι} (hij : i ≠ j) :
    corr (axis i) (axis j) A ∈ Ioo (-1 : ℝ) 1 := by
  apply corr_strict ha (axis_ne _) (axis_ne _)
  intro he
  have hz := congrFun he j
  simp [axis, Ne.symm hij] at hz
  exact (pair_pos ha (axis_ne i)).ne' hz

theorem axis_corr (A : Sq ι) (i j : ι) :
    corr (axis i) (axis j) A = A i j / (√(A i i) * √(A j j)) := by
  rw [corr, pair_axis, lengthOf, lengthOf, energy_axis, energy_axis]

theorem recover_pair (hb : B.PosDef) {i j : ι} (hi : A i i = B i i)
    (hj : A j j = B j j) (hc : corr (axis i) (axis j) A = corr (axis i) (axis j) B) :
    A i j = B i j := by
  rw [axis_corr, axis_corr, hi, hj] at hc
  have hp : 0 < √(B i i) * √(B j j) :=
    mul_pos (Real.sqrt_pos.mpr hb.diag_pos) (Real.sqrt_pos.mpr hb.diag_pos)
  exact (div_left_inj₀ hp.ne').mp hc

end SymplecticTomography

