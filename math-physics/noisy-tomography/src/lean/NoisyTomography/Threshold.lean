import NoisyTomography.TraceControl

/-! Exact convexity threshold. The flat direction breaks midpoint convexity below it. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


theorem cone_convex (ι : Type) [Fintype ι] [LinearOrder ι] :
    Convex ℝ {X : Form ι | X.PosDef} := by
  intro X hx Y hy a b ha hb e
  change X.PosDef at hx
  change Y.PosDef at hy
  rcases ha.eq_or_lt with rfl|ha'
  · simpa [show b = 1 by linarith] using hy
  rcases hb.eq_or_lt with rfl|hb'
  · simpa [show a = 1 by linarith] using hx
  exact (hx.smul ha').add (hy.smul hb')

def slope (V : μ → Label ι) (l : ℝ) (y : Vec μ) (X D : Form ι) :=
  quadratic V l X D - l * (y ⬝ᵥ values V D) - trace (X⁻¹*D)

theorem tangent_strict (h : ConvexRange V l) (y : Vec μ) (hx : X.PosDef) (hy : Y.PosDef)
    (e : X ≠ Y) : slope V l y X (Y-X) < loss V l y Y - loss V l y X := by
  rw [loss_gap,slope]
  linarith only [h.lower (Y-X) (by rw [transpose_sub,symmetric hx,symmetric hy]),strict_support hx hy e]

theorem slope_combine (V : μ → Label ι) (l : ℝ) (y : Vec μ)
    (X A D : Form ι) (s t : ℝ) :
    slope V l y X (s • A + t • D) = s*slope V l y X A + t*slope V l y X D := by
  simp only [slope,quad_add,quad_scale,read_add,read_scale,dotProduct_add,dotProduct_smul,
    Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul]
  ring

theorem strict_loss (h : ConvexRange V l) (y : Vec μ) :
    StrictConvexOn ℝ {X : Form ι | X.PosDef} (loss V l y) := by
  refine ⟨cone_convex ι,?_⟩
  intro X hx Y hy e a b ha hb hab
  let D := a • X + b • Y
  have hd : D.PosDef := cone_convex ι hx hy ha.le hb.le hab
  have h1 : D ≠ X := by
    intro hh
    have he : b • (Y-X) = 0 := by
      rw [smul_sub,sub_eq_zero,← add_left_cancel_iff (a := a • X),← add_smul,hab,one_smul]
      exact hh
    exact e (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hb.ne')).symm
  have h2 : D ≠ Y := by
    intro hh
    have he : a • (X-Y) = 0 := by
      rw [smul_sub,sub_eq_zero]
      have e' : a • X + b • Y = a • Y + b • Y := by rw [← add_smul,hab,one_smul]; exact hh
      exact add_right_cancel e'
    exact e (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left ha.ne'))
  have hf : a • (X-D) + b • (Y-D) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    exact sub_self _
  have sum := slope_combine V l y D (X-D) (Y-D) a b
  have v0 : values V 0 = 0 := by ext i; simp [values,energy,pair]
  have zero : slope V l y D 0 = 0 := by simp [slope,quadratic,B,v0]
  rw [hf,zero] at sum
  change loss V l y D < a*loss V l y X + b*loss V l y Y
  linarith only [mul_lt_mul_of_pos_left (tangent_strict h y hd hx h1) ha,
    mul_lt_mul_of_pos_left (tangent_strict h y hd hy h2) hb,sum,
    congrArg (fun t => t * loss V l y D) hab]

omit [LinearOrder ι] in
theorem two_sides (hx : X.PosDef) (hz : Zᵀ = Z) :
    ∃ s : ℝ, 0 < s ∧ (X+s • Z).PosDef ∧ (X+(-s) • Z).PosDef := by
  have a := small_move hx hz
  have b : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
  have c := (a.and (b.eventually a)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨s,hs,h1,h2⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and c).exists
  exact ⟨s,hs,h1,h2⟩

theorem log_scaled (hx : X.PosDef) {t : ℝ} (ht : 0 < t) :
    log (t • X).det = Fintype.card (Phase ι) * log t + log X.det := by
  rw [Matrix.det_smul, Real.log_mul (pow_ne_zero _ ht.ne') hx.det_pos.ne', Real.log_pow]

theorem midpoint_defect (V : μ → Label ι) (l : ℝ) (y : Vec μ) (hx : X.PosDef)
    {s t : ℝ} (ha : (X+s • Z).PosDef) (hb : (X+(-s) • Z).PosDef) (ht : 0 < t) :
    loss V l y (t • (X+s • Z)) + loss V l y (t • (X+(-s) • Z)) - 2*loss V l y (t • X) =
    t^2 * s^2 * quadratic V l Z Z + 2*log X.det - log (X+s • Z).det - log (X+(-s) • Z).det := by
  have f := loss_expand V l y (t • X) Z (t*s)
  have g := loss_expand V l y (t • X) Z (t*(-s))
  rw [← smul_smul,← smul_add,log_scaled ha ht,log_scaled hx ht] at f
  rw [← smul_smul,← smul_add,log_scaled hb ht,log_scaled hx ht] at g
  linarith only [f,g]

theorem fails_below (h : Sharp V γ) (hl : l < γ) (y : Vec μ) :
    ¬ ConvexOn ℝ {X : Form ι | X.PosDef} (loss V l y) := by
  obtain ⟨Z,hz⟩ := h.flat
  obtain ⟨s,hs,ha,hb⟩ := two_sides PosDef.one hz.1
  let A := (1 : Form ι) + s • Z
  let D := (1 : Form ι) + (-s) • Z
  let d := 2*log (1 : Form ι).det - log A.det - log D.det
  let t := √((|d|+1)/(s^2*(γ-l)))
  have hp : 0 < s^2*(γ-l) := mul_pos (sq_pos_of_pos hs) (sub_pos.mpr hl)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (by positivity) hp)
  have eq : t^2 * (s^2 * (γ-l)) = |d|+1 := by
    unfold t
    rw [Real.sq_sqrt (div_pos (by positivity) hp).le,div_mul_cancel₀ _ hp.ne']
  have q : quadratic V l Z Z = l-γ := by rw [quad_shift V l γ,hz.2.1,hz.2.2,mul_one,zero_add]
  have b := midpoint_defect V l y PosDef.one ha hb ht
  rw [q] at b
  intro hc
  have a := hc.2 (show t • A ∈ {X : Form ι | X.PosDef} from ha.smul ht)
    (show t • D ∈ {X : Form ι | X.PosDef} from hb.smul ht)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have mid : (1/2:ℝ) • (t • A) + (1/2:ℝ) • (t • D) = t • (1:Form ι) := by
    unfold A D
    module
  rw [mid,smul_eq_mul,smul_eq_mul] at a
  have pd := le_abs_self d
  unfold d A D at pd
  unfold A D at a
  linarith only [a,b,pd,eq]

end NoisyTomography
