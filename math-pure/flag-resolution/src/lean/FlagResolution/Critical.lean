module

public import FlagResolution.SingleCrossing

/-! # Unique positive transition and the smallest possible dimension cap -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open Set Real MeasureTheory

theorem gaussian_floor {h : ℝ} (hp : 0 < h) : floor6 h = max 0 (rise h) := by
  have u : m₁ h+m₂ h-m₀ h = rise h := by unfold m₁ m₂ m₀ rise Estimates.span; ring
  have v : 2*m₂ h-m₁ h = other h := by unfold m₁ m₂ other Estimates.span; ring
  rw [floor6,u,v]
  rcases le_total h left with l|l
  · exact congrArg (max 0) (max_eq_left (sub_nonneg.mp (difference_nn hp l)))
  rw [← max_assoc,max_eq_left ((other_nonpos l).trans (le_max_left _ _))]

theorem decreases {x y : ℝ} (p : 0 < x) (h : rise x ≤ 0) (t : x < y) :
    rise y < rise x := by
  have c : Continuous rise := continuous_iff_continuousAt.mpr fun u => (rise_rate u).continuousAt
  obtain ⟨u,⟨l,r⟩,e⟩ := exists_hasDerivAt_eq_slope _ _ p c.continuousOn (fun v _ => rise_rate v)
  obtain ⟨v,⟨s,_⟩,d⟩ := exists_hasDerivAt_eq_slope _ _ t c.continuousOn (fun v _ => rise_rate v)
  have b : 3*exp (-(4*u^2))-2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (phi_pos u)
    rw [e,rise_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have a : exp (-(4*v^2)) < exp (-(4*u^2)) :=
    exp_lt_exp.mpr (by nlinarith)
  have z := mul_neg_of_pos_of_neg (phi_pos v) (show 3*exp (-(4*v^2))-2 < 0 by linarith)
  rw [d] at z
  have := (div_lt_iff₀ (sub_pos.mpr t)).mp z
  linarith

theorem transition :
    ∃ h₀ ∈ Ioo left right, rise h₀ = 0 ∧
      ∀ h > 0, (h < h₀ → 0 < rise h) ∧ (h₀ < h → rise h < 0) := by
  have c : Continuous rise := continuous_iff_continuousAt.mpr fun u => (rise_rate u).continuousAt
  obtain ⟨t,b,e⟩ := intermediate_value_Ioo' separation.le c.continuousOn
    (show (0:ℝ) ∈ Ioo (rise right) (rise left) from ⟨rise_neg,rise_pos⟩)
  refine ⟨t,b,e,fun h hp => ⟨fun l => ?_,fun r => ?_⟩⟩
  · by_contra! v
    linarith [decreases hp v l]
  exact (decreases (positive_left.trans b.1) e.le r).trans_eq e

theorem light {P : Law} (b : P.tail 6 = 0) {h : ℝ} (e : fit h P) : P.capped 4 := by
  have m : P.μ {w | 6 ≤ (P.run w).dim} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp b
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp m,balance e] with w hw f
  have t := congrArg (fun v : ℝ => v*(P.run w).dim) f.c
  rw [scale_id] at t
  have a : 2*(P.run w).count (.C 0) = ((P.run w).dim:ℤ) := by
    exact_mod_cast (by linarith : 2*((P.run w).count (.C 0):ℝ) = (P.run w).dim)
  change ¬ 6 ≤ (P.run w).dim at hw
  omega

def caps (h : ℝ) := {D : ℕ | ∃ P : Law, fit h P ∧ P.capped D}

theorem exact_cap {h : ℝ} (hp : 0 < h) : IsLeast (caps h) (if 0 < rise h then 6 else 4) := by
  obtain ⟨P,_,p,e,_,d,_⟩ := attained ℚ hp le_rfl (gap_pos hp).le
  split
  · rename_i r
    refine ⟨⟨P,e,Filter.Eventually.of_forall fun w => (p w).2⟩,?_⟩
    rintro _ ⟨L,f,g⟩
    have k := (necessary hp f).1
    rw [gaussian_floor hp,max_eq_right r.le] at k
    exact tail_forces ((by positivity : 0 < 6*rise h).trans_le k) g
  rename_i r
  rw [gaussian_floor hp,max_eq_left (le_of_not_gt r),mul_zero] at d
  refine ⟨⟨P,e,light d e⟩,?_⟩
  rintro _ ⟨L,f,g⟩
  obtain ⟨a,b,_⟩ := order hp
  apply tail_forces (d := 4) _ g
  linarith [(tail_bounds hp f).low]

end FlagResolution.Window
