import NoisyTomography.Coercive

/-! Upper and lower stability results after the pure correction. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

variable {ι μ : Type} [Fintype ι] [LinearOrder ι] [Fintype μ]
  {V : μ → Label ι} {X Y Z G : Form ι} {y z : Vec μ} {l γ : ℝ}

theorem corrected_global (hx : Fits V l y X) (hy : Fits V l z Y) (h : Sharp V γ) (hl : γ < l)
    {k : ℝ} (hm : Margin V l k) :
    k*froSq (restore X-restore Y) ≤ 2*(l/√(l-γ) * size (y-z))^2 := by
  have b := (hx.gains hy h hl).2
  have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
  have e : (X-Y)ᵀ = X-Y := by rw [transpose_sub,symmetric hx.1,symmetric hy.1]
  rw [Real.sq_sqrt ((h.admissible hl.le).lower _ e)] at u
  have cmp := (restore_compare (symmetric hx.1) (symmetric hy.1)).2
  linarith only [u,hm.2 _ e,mul_le_mul_of_nonneg_left cmp hm.1.le]

theorem matrix_local (hx : Fits V l y X) (hy : Fits V l z Y) (h : ConvexRange V l) :
    froSq (X-Y) ≤ cost V * (l * (trace X * trace Y) * size (y-z))^2 := by
  have g := (hx.secant hy).le.trans (mul_le_mul_of_nonneg_left
    (dot_size (y-z) (values V (X-Y))) h.pos.le)
  have e := h.lower (X-Y) (by rw [transpose_sub,symmetric hx.1,symmetric hy.1])
  have s := hx.local_gain hy h
  rw [← values_sub] at s
  have t := mul_nonneg hx.1.posSemidef.trace_nonneg hy.1.posSemidef.trace_nonneg
  have a := mul_le_mul_of_nonneg_left s (mul_nonneg h.pos.le (size_nn (y-z)))
  have b : gap X Y ≤ l * size (y-z) * (l * cost V * (trace X * trace Y) * size (y-z)) := by
    linarith only [a,g,e]
  apply (gap_lower hx.1 hy.1).trans
  exact (mul_le_mul_of_nonneg_left b t).trans_eq (by ring)

theorem corrected_separation (h : Sharp V γ) :
    ∃ s c d t₀ : ℝ, 0 < s ∧ 0 < c ∧ 0 < d ∧ 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
    ∃ y z X Y, PositiveData y ∧ PositiveData z ∧ Fits V γ y X ∧ Fits V γ z Y ∧
      size y ≤ c*t ∧ size z ≤ c*t ∧ size (y-z) = 2*d/t ∧
      s*t ≤ size (values V X-values V Y) ∧
      restore X ∈ model ι ∧ restore Y ∈ model ι ∧
      γ/2*(s*t)^2 ≤ froSq (restore X-restore Y) := by
  obtain ⟨s,c,d,t₀,ps,pc,pd,pt,hk⟩ := critical_separation h
  refine ⟨s,c,d,max t₀ (√(4*d/s)),ps,pc,pd,pt.trans_le (le_max_left _ _),
    fun t ht => ?_⟩
  obtain ⟨hu,hv⟩ := max_le_iff.mp ht
  obtain ⟨y,z,X,Y,a,b,hx,hy,cx,cy,e,w⟩ := hk t hu
  refine ⟨y,z,X,Y,a,b,hx,hy,cx,cy,e,w,restored (symmetric hx.1),restored (symmetric hy.1),?_⟩
  have tp := pt.trans_le hu
  have t2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv 2
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ ps] at t2
  have delta : size (y-z) ≤ s*t/2 := by
    rw [e,div_le_iff₀ tp]
    linarith only [t2]
  apply le_trans _ (corrected_lower hx hy (h.admissible le_rfl))
  calc
    _ = γ * (s*t) * (s*t/2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left w h.pos.le)
      (by linarith) (by positivity) (mul_nonneg h.pos.le (size_nn _))

end NoisyTomography
