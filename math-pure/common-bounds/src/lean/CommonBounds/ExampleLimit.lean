module

public import CommonBounds.ZeroResponse

/-! # The exact coefficient for the ceiling with a flat deficit -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

theorem flat_exact {R : ℝ} (p : 0 < R) (u : R ≤ 1/4) :
    Tendsto (normalRatio (flatGap R) (1/2)) (𝓝[>] 0)
      (𝓝 (2*(3-2*Real.sqrt 2)/(3*R^3))) := by
  let z := Real.sqrt 2
  have zp : 0 < z := by unfold z; positivity
  have z2 : z^2 = 2 := Real.sq_sqrt (by norm_num)
  have za : z < 3/2 := by nlinarith
  have g : InteriorRoot (z/2) := ⟨by positivity,by linarith⟩
  have d : (z/2)^2 = 1/2 := by nlinarith
  have r : pivot (z/2) = z := by rw [pivot,d];ring
  have k : joinSlope (z/2) = z-1 := by
    unfold joinSlope
    field_simp
    nlinarith
  have m : joinRate (z/2) = 3-2*z := by
    unfold joinRate
    field_simp
    nlinarith
  have h : amplitude (z/2) = (3-2*z)/12 := by
    rw [amplitude,d,k,r,flat_power,show gammaSlope (1/2) = 1/3 by norm_num [gammaSlope],
      show z^(4:ℝ)=z^4 by norm_cast,show z^4 = 4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,z2];norm_num]
    ring
  have v := flat_slope (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨L,e,_⟩ := flat_limit (show (0:ℝ)<1/2 by norm_num) le_rfl
  obtain ⟨f,b⟩ := coefficient_curve v e
  have i : R/2 ∈ Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have t := b i
  rw [← d] at v b
  have a := g.exact_response v b i (τ:=5/2) (ρ:=1/2)
    (by norm_num) (by rw [k,m]; nlinarith [show z < 10/7 by nlinarith]) (by rw [r];nlinarith)
    (fun _ _ l => by rw [d,flat_agrees le_rfl l];ring)
  rw [h,d,flat_power,show (4:ℝ)-1=3 by norm_num,
    show (R/2)^(3:ℝ)=(R/2)^3 by norm_cast] at a
  have eq : trimGap (flatGap (1/2)) (R/2) = flatGap R := by
    funext x
    unfold trimGap flatGap
    rw [min_right_comm _ (1-x),min_assoc _ _ (R/2),min_eq_right (by linarith : R/2 ≤ 1/2/2)]
  have val : f (R/2) = 2*(3-2*z)/(3*R^3) := by
    field_simp
    linarith
  rw [eq,val] at t
  exact t

end CommonBounds
