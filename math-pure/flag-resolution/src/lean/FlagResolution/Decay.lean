module

public import FlagResolution.Gaussian

/-! # Gaussian interval comparisons at fixed positive spacing -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Real Set MeasureTheory Filter Topology

theorem gaussian_profile {h : ℝ} (hh : 0 < h) : Grid.Profile Q h where
  pos := hh
  symm := gaussian_neg
  down := gaussian_strict.antitone
  convex n := by
    have u := diff_strict (mul_nonneg (Nat.cast_nonneg n) hh.le)
      (show (n:ℝ)*h < ((n:ℝ)+1)*h by linarith) hh
    unfold Grid.drop radius
    push_cast
    rw [show ((n:ℝ)+1+1)*h = ((n:ℝ)+1)*h+h by ring]
    convert u.le using 2
    rw [add_mul,one_mul]
  last := gaussian_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh)

theorem saving_pos {a b c : ℝ} (ha : 0 ≤ a) (ab : a < b) (bc : b < c) :
    0 < saving Q a b c := by
  have t := diff_strict (show 0 ≤ b by linarith) (show b < 2*c-b by linarith)
    (show 0 < b-a by linarith)
  rw [show 2*c-b+(b-a) = 2*c-a by ring,show b+(b-a) = 2*b-a by ring] at t
  exact sub_pos.mpr t

theorem one_extra {h : ℝ} {P : Law} {s : Set ℝ} (hh : 0 < h)
    (e : P.matchesOn (flat Q) s) (neg : ∀ x ∈ s, -x ∈ s) (sub : grid h ⊆ s)
    (i : ℕ) {x : ℝ} (a : x ∈ s) (l : i*h < x) (u : x < radius h i) :
    P.invDim < 1/2 - Q h := by
  have f := (gaussian_profile hh).refinement e neg sub i a l u
  rw [gaussian_half] at f
  linarith [saving_pos (mul_nonneg (Nat.cast_nonneg _) hh.le) l u]

theorem phi_ratio {x y h : ℝ} (hh : 0 < h) (hy : x ≤ y) :
    φ (y+h) ≤ exp (-(h*x+h^2/2)) * φ y := by
  unfold φ
  rw [mul_left_comm _ c₀,← exp_add]
  apply mul_le_mul_of_nonneg_left _ c_pos.le
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hy hh.le]

theorem gaussian_ratio (x : ℝ) {h : ℝ} (hh : 0 < h) :
    Q (x+h) ≤ exp (-(h*x+h^2/2)) * Q x := by
  let a := exp (-(h*x+h^2/2))
  let f := fun y => Q (y+h) - a*Q y
  have d (y : ℝ) : HasDerivAt f (-φ (y+h)*1-a*(-φ y)) y := by
    have u := (gaussian_deriv (y+h)).comp y ((hasDerivAt_id' y).add_const h)
    exact u.sub ((gaussian_deriv y).const_mul a)
  have g : MonotoneOn f (Ici x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x)
    · exact fun y _ => (d y).continuousAt.continuousWithinAt
    · exact fun y _ => (d y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [(d y).deriv]
    have z : φ (y+h) ≤ a * φ y := phi_ratio hh (interior_subset hy)
    linarith
  have t : Tendsto f atTop (𝓝 0) := by
    have u := (gaussian_zero.comp (tendsto_atTop_add_const_right atTop h tendsto_id)).sub
      (gaussian_zero.const_mul a)
    rwa [mul_zero,sub_zero] at u
  have z : f x ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds t
    filter_upwards [eventually_ge_atTop x] with y hy
    exact g le_rfl hy hy
  exact sub_nonpos.mp z

theorem ratio_step {h : ℝ} (hh : 0 < h) (k : ℕ) :
    Q (radius h k) ≤ exp (-(h^2)) ^ k * Q (k*h) := by
  rw [radius,add_mul,one_mul,← exp_natCast_mul]
  apply (gaussian_ratio _ hh).trans
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (gaussian_nn _)
  nlinarith [sq_nonneg h]

end FlagResolution
