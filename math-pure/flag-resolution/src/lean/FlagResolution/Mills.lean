module

public import FlagResolution.Decay

/-! # A Gaussian tail ratio and existence of the inverse tail -/

@[expose] public section
noncomputable section
namespace FlagResolution
open Set Filter Real Topology

theorem monotone_hazard {a b : ℝ} (h : a < b) :
    φ a / Q a ≤ φ b / Q b := by
  have e := gaussian_ratio a (sub_pos.mpr h)
  rw [show a+(b-a)=b by ring] at e
  have k : exp (-((b-a)*a + (b-a)^2/2))*φ a = φ b := by
    unfold φ
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  rw [div_le_div_iff₀ (gaussian_pos a) (gaussian_pos b),← k]
  linarith [mul_le_mul_of_nonneg_left e (phi_pos a).le]

theorem log_concave_bound {a b : ℝ} (h : a < b) :
    Q a * Q (2*b-a) ≤ Q b ^ 2 := by
  let d := b-a
  have p : 0 < d := sub_pos.mpr h
  let F := fun x => Q (x+d) / Q x
  have hd (x : ℝ) :
      HasDerivAt F ((-φ (x+d)*1*Q x - Q (x+d)*(-φ x))/(Q x)^2) x := by
    have e := (gaussian_deriv (x+d)).comp x ((hasDerivAt_id' x).add_const d)
    exact e.div (gaussian_deriv x) (gaussian_pos x).ne'
  have r : Antitone F := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have u := monotone_hazard (show x < x+d by linarith)
    rw [div_le_div_iff₀ (gaussian_pos _) (gaussian_pos _)] at u
    linarith
  have e := r h.le
  unfold F at e
  rw [show a+d=b by unfold d; ring,show b+d=2*b-a by unfold d; ring,
    div_le_div_iff₀ (gaussian_pos _) (gaussian_pos _)] at e
  linarith

theorem gauss_quantile (x : ℝ) (h : x ∈ Ioc (0:ℝ) (1/2)) :
    ∃ a : ℝ, 0 ≤ a ∧ Q a = x := by
  obtain ⟨b,u,v⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (gaussian_zero.eventually (gt_mem_nhds h.1))).exists
  obtain ⟨a,e,w⟩ := intermediate_value_Icc' u gaussian_cont.continuousOn
    (show x ∈ Icc (Q b) (Q 0) by rw [gaussian_half]; exact ⟨v.le,h.2⟩)
  exact ⟨a,e.1,w⟩

end FlagResolution
