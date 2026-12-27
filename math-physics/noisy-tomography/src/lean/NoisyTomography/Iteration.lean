import NoisyTomography.Update

/-! A geometric certificate using only the readings, also at the critical value. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


def radiusSq (V : μ → Label ι) (l : ℝ) (y : Vec μ) :=
  (2*dim ι+l*normSq y)*quadratic V l 1 1

def initialSq (V : μ → Label ι) (l : ℝ) (y : Vec μ) := dim ι + radiusSq V l y

def envelope (V : μ → Label ι) (l : ℝ) (y : Vec μ) :=
  1 + 2*radiusSq V l y + dim ι * initialSq V l y

def rate (V : μ → Label ι) (l : ℝ) (y : Vec μ) :=
  envelope V l y / (envelope V l y + 2 * stepSize V l)

def path (V : μ → Label ι) (l : ℝ) (y : Vec μ) : ℕ → Form ι
  | 0 => 1
  | n+1 => iterateOnce V l y (path V l y n)

theorem dim_nn (ι : Type) [Fintype ι] : 0 ≤ dim ι := Nat.cast_nonneg _

theorem radius_nn (h : ConvexRange V l) (y : Vec μ) : 0 ≤ radiusSq V l y :=
  mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (dim_nn _))
    (mul_nonneg h.pos.le (Certificate.norm_nonneg _))) (h.lower _ transpose_one)

theorem envelope_pos (h : ConvexRange V l) (y : Vec μ) : 0 < envelope V l y := by
  have := radius_nn h y
  have := dim_nn ι
  unfold envelope initialSq
  positivity

theorem rate_range (h : ConvexRange V l) (y : Vec μ) : rate V l y ∈ Ioo (0:ℝ) 1 := by
  have a := envelope_pos h y
  have b := step_pos h
  exact ⟨div_pos a (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem path_pd (h : ConvexRange V l) (y : Vec μ) (k : ℕ) : (path V l y k).PosDef := by
  cases k with
  | zero => exact PosDef.one
  | succ => exact step_pd h _ _

theorem fro_one : froSq (1 : Form ι) = dim ι := by
  rw [froSq,transpose_one,one_mul,trace_one,dim]

theorem Fits.initial (hx : Fits V l y X) (h : ConvexRange V l) :
    froSq (1-X) ≤ initialSq V l y := by
  have b : froSq X ≤ radiusSq V l y := (fro_trace hx.1).trans (hx.trace_control h)
  rw [froSq,transpose_sub,transpose_one,symmetric hx.1,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_sub,trace_sub,trace_one]
  rw [froSq,symmetric hx.1] at b
  unfold initialSq dim
  linarith only [b,hx.1.posSemidef.trace_nonneg]

theorem trace_box (hx : Fits V l y X) (h : ConvexRange V l)
    (hz : froSq (Z-X) ≤ initialSq V l y) : trace Z * trace X ≤ envelope V l y := by
  have b := trace_cauchy (1 : Form ι) (Z-X)
  rw [one_mul,trace_sub,fro_one] at b
  have r : trace X^2 ≤ radiusSq V l y := hx.trace_control h
  unfold envelope
  nlinarith only [b.trans (mul_le_mul_of_nonneg_left hz (dim_nn ι)),r,sq_nonneg (trace Z-2*trace X),
    sq_nonneg (trace Z),sq_nonneg (trace X)]

theorem Fits.contract (hx : Fits V l y X) (h : ConvexRange V l)
    (hz : Zᵀ = Z) (h0 : froSq (Z-X) ≤ initialSq V l y) :
    froSq (iterateOnce V l y Z - X) ≤ rate V l y * froSq (Z-X) := by
  let D := iterateOnce V l y Z
  have e : froSq (D-X) + 2*stepSize V l * gap D X ≤ froSq (Z-X) := step_decay h hx hz
  have hd : D.PosDef := step_pd h _ _
  have pg := gap_nonneg hd hx.1
  have ps := step_pos h
  have b : froSq (D-X) ≤ initialSq V l y :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) pg)).trans (e.trans h0)
  have u := (gap_lower hd hx.1).trans (mul_le_mul_of_nonneg_right (trace_box hx h b) pg)
  have pt := envelope_pos h y
  change froSq (D-X) ≤ _
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e pt.le,mul_le_mul_of_nonneg_left u ps.le]

theorem Fits.geometric (hx : Fits V l y X) (h : ConvexRange V l) (k : ℕ) :
    froSq (path V l y k - X) ≤ rate V l y ^ k * initialSq V l y := by
  have a := rate_range h y
  have b : 0 ≤ initialSq V l y := (fro_nonneg _).trans (hx.initial h)
  induction k with
  | zero => rw [path,pow_zero,one_mul]; exact hx.initial h
  | succ k ih =>
    have ini := ih.trans (mul_le_of_le_one_left b (pow_le_one₀ a.1.le a.2.le))
    rw [path,pow_succ',mul_assoc]
    exact (hx.contract h (symmetric (path_pd h y k)) ini).trans (mul_le_mul_of_nonneg_left ih a.1.le)

theorem stops (h : ConvexRange V l) (y : Vec μ) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, rate V l y ^ k * initialSq V l y < ε^2 := by
  have b := rate_range h y
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one b.1.le b.2).mul_const (initialSq V l y)
  rw [zero_mul] at u
  exact (u.eventually_lt_const (sq_pos_of_pos he)).exists

end NoisyTomography
