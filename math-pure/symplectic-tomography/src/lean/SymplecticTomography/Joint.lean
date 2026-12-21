import SymplecticTomography.Quadrants
import SymplecticTomography.SmoothBound

/-! Two arbitrary thresholds under a bivariate Gaussian law. At a
dependent pair a single quadratic reading simulates the answer. -/
noncomputable section
open Set Filter Real MeasureTheory ProbabilityTheory Topology
open scoped Matrix.Norms.Operator

namespace SymplecticTomography.Quadrant

def event (l m s a b : ℝ) :=
  {p : ℝ × ℝ | a ≤ l * p.1 ∧ b ≤ m * p.1 - s * p.2}

def prob (l m s a b : ℝ) := (normal.prod normal).real (event l m s a b)

theorem probability {l s : ℝ} (hl : 0 < l) (hs : 0 < s) (m a b : ℝ) :
    prob l m s a b = mass (m / s, -b / s) (a / l) := by
  have he : MeasurableSet (event l m s a b) :=
    (measurableSet_le measurable_const (by fun_prop : Measurable fun p : R2 => l*p.1)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable fun p : R2 => m*p.1-s*p.2))
  rw [prob, ← integral_indicator_one he, integral_prod ((event l m s a b).indicator 1) ((integrable_const (1 : ℝ)).indicator he),
    mass, setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  congr 1
  funext t
  by_cases h : a / l ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr h), Phi, cdf_eq_real,
      ← integral_indicator_one measurableSet_Iic]
    have ha := (div_le_iff₀ hl).mp h
    rw [mul_comm] at ha
    have heq (z : ℝ) : (t,z) ∈ event l m s a b ↔ z ∈ Iic (arg (m/s,-b/s) t) := by
      simp only [event,mem_ofPred_eq,ha,true_and,mem_Iic,arg]
      rw [← mul_div_assoc, ← add_div, le_div_iff₀ hs]
      constructor <;> intro h' <;> nlinarith
    congr 1
    ext z
    simp only [indicator, heq,Pi.one_apply]
  · have ha : ¬ a ≤ l * t := by rwa [mul_comm, ← div_le_iff₀ hl]
    rw [indicator_of_notMem (show t ∉ Ici (a/l) from h)]
    simp [indicator,event,ha]

variable {α : Type} [Fintype α] {G : Sq α} {x y : Vec α}

def independent (x y : Vec α) := x ≠ 0 ∧ ∀ k : ℝ, y ≠ k • x

def along (x y : Vec α) (G : Sq α) := pair G x y / lengthOf G x

def across (x y : Vec α) (G : Sq α) := √(energy y G - along x y G ^ 2)

def joint (x y : Vec α) (a b : ℝ) (G : Sq α) :=
  prob (lengthOf G x) (along x y G) (across x y G) a b

theorem across_pos (hg : G.PosDef) (h : independent x y) :
    0 < energy y G - along x y G ^ 2 := by
  have he : 0 < energy x G := pair_pos hg h.1
  have hn : energy x G • y - pair G x y • x ≠ 0 := by
    intro hz
    have ht := congrArg (fun z => (energy x G)⁻¹ • z) (sub_eq_zero.mp hz)
    rw [inv_smul_smul₀ he.ne',smul_smul] at ht
    exact h.2 _ ht
  have hp := pair_pos hg hn
  rw [gram_identity hg] at hp
  rw [along, div_pow, length_sq hg, sub_pos, div_lt_iff₀ he]
  have := pos_of_mul_pos_right hp he.le
  nlinarith

theorem joint_C1 (hg : G.PosDef) (h : independent x y) (a b : ℝ) :
    ContDiffAt ℝ 1 (joint x y a b) G := by
  have hl := length_pos hg h.1
  have ht := across_pos hg h
  have hs : 0 < across x y G := sqrt_pos.mpr ht
  have cl : AnalyticAt ℝ (fun H => lengthOf H x) G :=
    (sqrt_analytic (pair_pos hg h.1)).comp (f := energy x) (analytic_energy x G)
  have cm : AnalyticAt ℝ (along x y) G := (analytic_pair x y G).div cl hl.ne'
  have cs : AnalyticAt ℝ (across x y) G :=
    (sqrt_analytic ht).comp (f := fun H => energy y H - along x y H ^ 2)
      ((analytic_energy y G).fun_sub (cm.fun_pow 2))
  let pack (H : Sq α) := (a / lengthOf H x, along x y H / across x y H, -b / across x y H)
  have ck : ContDiffAt ℝ 1 pack G :=
    (contDiffAt_const.div cl.contDiffAt hl.ne').prodMk
      ((cm.contDiffAt.div cs.contDiffAt hs.ne').prodMk (contDiffAt_const.div cs.contDiffAt hs.ne'))
  apply (mass_C1.contDiffAt.comp G ck).congr_of_eventuallyEq
  filter_upwards [cl.continuousAt.eventually (lt_mem_nhds hl),
    cs.continuousAt.eventually (lt_mem_nhds hs)] with H h₁ h₂
  exact probability h₁ h₂ _ _ _


theorem dependent (G : Sq α) (x : Vec α) (k : ℝ) :
    pair G x (k • x) = k * energy x G ∧ energy (k • x) G = k ^ 2 * energy x G := by
  simp only [energy,pair_smul_l,pair_smul_r, sq, mul_assoc, and_self]

/-- The symmetric 2 by 2 matrix of inner products of the two rows of
the triangular Gaussian representation, including singular pairs. -/
theorem rows (hg : G.PosDef) (x y : Vec α) :
    lengthOf G x ^ 2 = energy x G ∧
    lengthOf G x * along x y G = pair G x y ∧
    along x y G ^ 2 + across x y G ^ 2 = energy y G := by
  refine ⟨length_sq hg _,?_,?_⟩
  · by_cases hx : x = 0
    · simp [hx,along,pair]
    exact mul_div_cancel₀ _ (length_pos hg hx).ne'
  · have h : 0 ≤ energy y G - along x y G ^ 2 := by
      by_cases hx : x = 0
      · simpa [hx,along,pair,energy] using pair_nonneg hg y
      have hn := pair_nonneg hg (energy x G • y - pair G x y • x)
      rw [gram_identity hg] at hn
      have hp : 0 < energy x G := pair_pos hg hx
      rw [along,div_pow,length_sq hg,sub_nonneg,div_le_iff₀ hp,mul_comm (energy y G)]
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)
    rw [across,sq_sqrt h,add_sub_cancel]

structure Request (α : Type) where
  x : Vec α
  y : Vec α
  a : ℝ
  b : ℝ

def query (q : Request α) := joint q.x q.y q.a q.b

open scoped Classical in
def representative (q : Request α) :=
  if independent q.x q.y then query q else if q.x = 0 then energy q.y else energy q.x

theorem regular (q : Request α) (hg : G.PosDef) :
    ContDiffAt ℝ 1 (representative q) G := by
  unfold representative
  split
  · exact joint_C1 hg ‹_› _ _
  split <;> exact (analytic_energy _ _).contDiffAt

theorem simulate (q : Request α) {H : Sq α} (he : representative q G = representative q H) :
    query q G = query q H := by
  unfold representative at he
  split at he
  · exact he
  next hn =>
    unfold query joint across along lengthOf
    split at he
    next hx =>
      simp only [hx,he]
      simp [energy,pair]
    next hx =>
        obtain ⟨k,hk⟩ := not_forall.mp (show ¬∀ k : ℝ, q.y ≠ k • q.x from fun h => hn ⟨hx,h⟩)
        rw [not_ne_iff] at hk
        simp only [hk,(dependent _ _ _).1,(dependent _ _ _).2,he]

theorem lower {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ}
    (h : Solves (query (α := Phase ι)) id n (model ι)) : budget ι ≤ n :=
  Local.smooth_lower (read := representative) (fun q _ hg => regular q hg.1)
    (h.simulate fun q => ⟨q,fun _ _ _ _ he => simulate q he⟩)

end SymplecticTomography.Quadrant
