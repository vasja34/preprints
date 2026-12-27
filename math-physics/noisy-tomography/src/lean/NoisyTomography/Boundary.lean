import NoisyTomography.Sharpness

/-! A sharp quadratic amplification scale at the critical penalty. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}


theorem critical_separation (h : Sharp V γ) :
    ∃ s c d t₀ : ℝ, 0 < s ∧ 0 < c ∧ 0 < d ∧ 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    ∃ y z X Y, PositiveData y ∧ PositiveData z ∧ Fits V γ y X ∧ Fits V γ z Y ∧
      size y ≤ c*t ∧ size z ≤ c*t ∧ size (y-z) = 2*d/t ∧
      s*t ≤ size (values V X-values V Y) := by
  have ok := h.admissible le_rfl
  obtain ⟨Z,hz⟩ := h.flat
  obtain ⟨s,hs,ha,hb⟩ := two_sides (center_positive ok) hz.1
  let c := size (drive V γ)+s
  let d := (2*dim ι+1)/(γ*s)
  have hd : 0 < d := div_pos (by unfold dim; positivity) (mul_pos h.pos hs)
  have hp := Real.sqrt_pos.mpr (div_pos hd hs)
  refine ⟨s,c,d,√(d/s),hs,add_pos_of_nonneg_of_pos (size_nn _) hs,hd,hp,fun t ht => ?_⟩
  have pt := hp.trans_le ht
  let b := d/t
  have pb : 0 < b := div_pos hd pt
  have bs : |b| ≤ t*s := by
    rw [abs_of_pos pb]
    have u := pow_le_pow_left₀ hp.le ht 2
    rw [Real.sq_sqrt (div_pos hd hs).le,div_le_iff₀ hs] at u
    apply (div_le_iff₀ pt).mpr
    linarith only [u]
  have bn : |-b| ≤ t*s := by rwa [abs_neg]
  obtain ⟨X,hx⟩ := exists_fit ok (data V γ Z t b)
  obtain ⟨Y,hy⟩ := exists_fit ok (data V γ Z t (-b))
  refine ⟨_,_,_,_,data_positive ok pt ha hb bs,data_positive ok pt ha hb bn,hx,hy,
    ray_size hz γ pt bs,ray_size hz γ pt bn,?_,?_⟩
  · rw [data_gap hz γ t pb.le, mul_div_assoc]
  have pos := mul_pos h.pos pb
  have f : γ*b-(γ-γ)*t*s = γ*b := by ring
  have a := ray_pair h le_rfl hz pt ha hb (show 0 ≤ γ*b - (γ-γ)*t*s by rw [f]; exact pos.le) hx hy
  rw [f] at a
  have b1 : (γ*b)*(s*t) = 2*dim ι+1 := by
    unfold b d
    have := h.pos
    field_simp
  apply le_of_mul_le_mul_left _ pos
  linarith only [a,b1]

def cost (V : μ → Label ι) := ∑ i, froSq (outer (V i))

omit [LinearOrder ι] in
theorem measurement_cost (V : μ → Label ι) (X : Form ι) :
    normSq (values V X) ≤ cost V * froSq X := by
  rw [normSq,cost,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : values V X i = trace (outer (V i)*X) := by
    rw [trace_mul_comm,outer,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]; rfl
  rw [e]
  exact trace_cauchy _ _

theorem Fits.trace_control (hx : Fits V l y X) (h : ConvexRange V l) :
    trace X ^ 2 ≤ (2*dim ι+l*normSq y)*quadratic V l 1 1 := by
  have f := hx.stationary.2 X (symmetric hx.1)
  rw [nonsing_inv_mul X (det_unit hx.1),trace_one] at f
  have b := Certificate.norm_nonneg (values V X-y)
  rw [norm_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (values V X) y,
    ← norm_dot,← norm_dot] at b
  apply (trace_bound h hx.1).trans
  apply mul_le_mul_of_nonneg_right _ (h.lower _ transpose_one)
  unfold dim
  rw [quadratic,← norm_dot] at f ⊢
  linarith only [base_nonneg hx.1,mul_nonneg h.pos.le b,f]

theorem Fits.local_gain (hx : Fits V l y X) (hy : Fits V l z Y) (h : ConvexRange V l) :
    size (values V X-values V Y) ≤
      l * cost V * (trace X * trace Y) * size (y-z) := by
  have hc : 0 ≤ cost V := Finset.sum_nonneg fun _ _ => fro_nonneg _
  have ht := mul_nonneg hx.1.posSemidef.trace_nonneg hy.1.posSemidef.trace_nonneg
  have eq := hx.secant hy
  have u := h.lower (X-Y) (by rw [transpose_sub,symmetric hx.1,symmetric hy.1])
  have g : gap X Y ≤ l * (size (y-z) * size (values V (X-Y))) := by
    exact ((le_add_of_nonneg_left u).trans_eq eq).trans
      (mul_le_mul_of_nonneg_left (dot_size _ _) h.pos.le)
  have b := (measurement_cost V (X-Y)).trans (mul_le_mul_of_nonneg_left
    ((gap_lower hx.1 hy.1).trans (mul_le_mul_of_nonneg_left g ht)) hc)
  rw [← values_sub]
  have a := mul_gain (mul_nonneg (mul_nonneg (mul_nonneg h.pos.le hc) ht) (size_nn (y-z)))
    (size_nn (values V (X-Y))) (c := 1) (by rw [one_mul,size_sq]; linarith only [b])
  rwa [one_mul] at a

end NoisyTomography
