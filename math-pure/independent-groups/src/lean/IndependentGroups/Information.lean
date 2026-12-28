module

public import IndependentGroups.Payment

@[expose] public section
noncomputable section
namespace IndependentGroups


variable {ι : Type*}

theorem mean_log (s : Finset ι) (p x : ι → ℝ) {m : ℝ}
    (mass : ∑ i ∈ s, p i = 1) (pos : ∀ i ∈ s, 0 ≤ p i)
    (hx : ∀ i ∈ s, 0 < x i) (hm : 0 < m)
    (avg : ∑ i ∈ s, p i * x i ≤ m) :
    ∑ i ∈ s, p i * Real.log (x i) ≤ Real.log m := by
  have h : (∑ i ∈ s, (p i * Real.log (x i) - p i * Real.log m)) ≤
      ∑ i ∈ s, (p i*x i/m - p i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have lead := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hm)
    rw [Real.log_div (hx i hi).ne' hm.ne'] at lead
    have u := mul_le_mul_of_nonneg_left lead (pos i hi)
    simpa [mul_sub, mul_div_assoc] using u
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ←Finset.sum_div,mass,one_mul] at h
  linarith [(div_le_one hm).mpr avg]

theorem symbol_entropy (s : Finset ι) (p : ι → ℝ) {b : ℝ}
    (mass : ∑ i ∈ s, p i = 1) (pos : ∀ i ∈ s, 0 < p i) (hb : 0 < b) :
    ∑ i ∈ s, p i * Real.log (b*p i) ≤ Real.log (b * ∑ i ∈ s, p i^2) := by
  have nonempty : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at mass
    norm_num at mass
  refine mean_log s p _ mass (fun i hi => (pos i hi).le) (fun i hi => mul_pos hb (pos i hi))
    (mul_pos hb (Finset.sum_pos (fun i hi => pow_pos (pos i hi) 2) nonempty)) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by ring_nf; exact le_rfl

theorem posterior_lift (s : Finset ι) (μ ν z : ι → ℝ) (q : ℝ)
    (law : ∑ i ∈ s, ν i = 1)
    (density : ∀ i ∈ s, μ i * z i = q * ν i) :
    (∑ i ∈ s, μ i * z i) = q := by
  rw [Finset.sum_congr rfl density, ←Finset.mul_sum, law, mul_one]

theorem posterior_accept {μ ν q : ℝ} (hm : 0 < μ) (hn : 0 ≤ ν) (hq : 0 < q)
    (dominated : q * ν ≤ μ) :
    q*ν/μ ∈ Set.Icc (0:ℝ) 1 ∧ μ*(q*ν/μ) = q*ν := by
  refine ⟨⟨div_nonneg (mul_nonneg hq.le hn) hm.le, (div_le_one hm).mpr dominated⟩, ?_⟩
  field_simp

theorem message_log_cost {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (h : p*r ≤ 1) :
    Real.log r ≤ -Real.log p := by
  have hlog := Real.log_le_log (mul_pos hp hr) h
  rw [Real.log_mul hp.ne' hr.ne', Real.log_one] at hlog
  linarith

theorem aux_information (s : Finset ι) (p K D : ι → ℝ) {a d : ℝ}
    (hd : 0 < d) (pos : ∀ i ∈ s, 0 ≤ p i) (mass : ∑ i ∈ s, p i = 1)
    (cap : ∀ i ∈ s, K i ≤ a) (atom : ∀ i ∈ s, d*K i ≤ a*D i) :
    ∑ i ∈ s, p i * K i ≤ min a (a*(∑ i ∈ s, p i * D i)/d) := by
  apply le_min
  · have h := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (cap i hi) (pos i hi)
    rwa [←Finset.sum_mul, mass, one_mul] at h
  rw [le_div_iff₀ hd, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  linarith [mul_le_mul_of_nonneg_left (atom i hi) (pos i hi)]

theorem conditional_step {a d H z : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h : z ≤ a*(H-z)/d) : z ≤ a*H/(d+a) := by
  rw [le_div_iff₀ hd] at h
  rw [le_div_iff₀ (add_pos hd ha)]
  linarith

theorem chord_cap {Y D a d : ℝ} (hd : 0 < d)
    (cap : Y ≤ a) (base : 0 ≤ a) (small : D ≤ d → Y ≤ a*D/d) :
    d*Y ≤ a*D := by
  rcases le_total D d with h|h
  · linarith [(le_div_iff₀ hd).mp (small h)]
  · nlinarith

end IndependentGroups
