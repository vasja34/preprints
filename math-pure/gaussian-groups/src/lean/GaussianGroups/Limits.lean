module

public import GaussianGroups.Comparison
public import GaussianGroups.Trace
public import GaussianGroups.Endpoints

@[expose] public section
noncomputable section
namespace GaussianGroups

open Filter Topology

theorem rho_difference {s r a g θ : ℝ} (sigma : s^2 = 1-a^2)
    (rho : r^2 = 1-a^2*θ^2) (gap : g = 1-θ) (pos : 0 < r+s) :
    r-s = a^2*g*(1+θ)/(r+s) := by
  rw [gap,eq_div_iff pos.ne']
  linarith

theorem shifted_width {s z b u a θ r w : ℝ} (hr : 0 < r)
    (input : u = s*z+a*b) (cut : w = (u-a*θ*b)/r) :
    b*(w-z) = (a*(1-θ)*b^2-(r-s)*b*z)/r := by
  rw [cut,input];field_simp;ring

theorem width_below {s b u a g r w : ℝ} (hr : 0 < r)
    (input : u = b*(s+a*(1-g/2))) (cut : w = (u-a*(1-g)*b)/r)
    (err : r-s ≤ a*g/4) :
    a*g*b^2/4 ≤ r*(b*(w-b)) := by
  rw [cut,input]
  have t := mul_le_mul_of_nonneg_right err (sq_nonneg b)
  field_simp
  linarith

theorem tree_scale {a h L t d : ℝ} (ht : 0 < t) (_hL : 0 < L) (a3 : a=t^3)
    (scale : h=L*t^4) (tree : d^2 * h ≤ 4*a^2) : d^2*L ≤ 4*t^2 := by
  apply (mul_le_mul_iff_left₀ (pow_pos ht 4)).mp
  rw [a3,scale] at tree
  linarith

theorem uniform_envelope {y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n)
    (h : ∀ x : ℝ, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, y n ≤ Real.exp x + e n) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  obtain ⟨e,he,le⟩ := h (Real.log (ε/2))
  filter_upwards [le, (Metric.tendsto_nhds.mp he) (ε/2) (half_pos hp)] with n hn small
  rw [Real.exp_log (half_pos hp)] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy n)]
  rw [Real.dist_eq, sub_zero] at small
  linarith [le_abs_self (e n)]

theorem block_limit {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0:ℝ) 1)
    (small : Tendsto (fun n : ℕ => (n:ℝ)*(1-p n)) atTop (𝓝 0)) :
    Tendsto (fun n => p n^n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(Metric.tendsto_nhds.mp small) ε he] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  have lo := (hp n).1
  have hi := (hp n).2
  have k := raise_to_blocks lo le_rfl hi n
  rw [one_pow] at k
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ lo hi))]
  exact k.trans_lt ((le_abs_self _).trans_lt hn)

theorem finite_scalar {μ s a x y z : ℝ} (hμ : 0 < μ) (hs : 0 < s)
    (few : x ≤ 4/μ) (survive : y ≤ μ/s) (union : a ≤ x+2*y/μ)
    (den : z ≤ μ) (hz : 0 < z) :
    a ≤ 4/z + 2/s := by
  have e : 2*y/μ ≤ 2/s := by
    rw [div_le_div_iff₀ hμ hs]
    have h := (le_div_iff₀ hs).mp survive
    linarith
  exact union.trans (add_le_add (few.trans (div_le_div_of_nonneg_left (by norm_num) hz den)) e)

theorem two_sided {x y miss extra : ℝ}
    (ab : x-y ≤ miss) (ba : y-x ≤ extra) (hmiss : 0 ≤ miss) (hextra : 0 ≤ extra) :
    |x-y| ≤ miss+extra := abs_le.mpr ⟨by linarith,by linarith⟩

theorem reduction_limit {p b a : ℕ → ℝ} {c l : ℝ}
    (bound : ∀ᶠ n in atTop, |p n-b n| ≤ c*a n)
    (scale : Tendsto a atTop (𝓝 0)) (known : Tendsto b atTop (𝓝 l)) :
    Tendsto p atTop (𝓝 l) := by
  have h : Tendsto (fun n => c*a n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul scale
  have upper := known.add h
  have lower := known.sub h
  simp only [add_zero,sub_zero] at upper lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [bound] with n hn
    linarith [(abs_le.mp hn).1]
  · filter_upwards [bound] with n hn
    linarith [(abs_le.mp hn).2]

end GaussianGroups
