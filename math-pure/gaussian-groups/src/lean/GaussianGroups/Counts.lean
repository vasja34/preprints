module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace GaussianGroups

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A quadratic bill on a probability space. Only the first two moments
    and the pointwise cost of the designated event enter. -/
theorem bill {f : Ω → ℝ} (hf : Integrable f μ)
    (h2 : Integrable (fun x => (f x)^2) μ) {s : Set Ω} (hs : MeasurableSet s)
    (c b : ℝ) (pay : ∀ x, s.indicator (fun _ => c) x ≤ (f x)^2-b*f x+c) :
    μ.real s * c ≤ (∫ x, (f x)^2 ∂μ) - b*(∫ x, f x ∂μ) + c := by
  have h := hf.const_mul b
  have hj : Integrable (fun x => (f x)^2-b*f x) μ := h2.sub h
  have k := integral_mono ((integrable_const c).indicator hs)
    ((h2.sub h).add (integrable_const c)) pay
  change (∫ x, s.indicator (fun _ => c) x ∂μ) ≤
    ∫ x, (f x)^2-b*f x+c ∂μ at k
  rw [integral_indicator_const c hs,smul_eq_mul,
    integral_add hj (integrable_const c)] at k
  change _ ≤ (∫ x, (f x)^2-b*f x ∂μ) + (∫ _ : Ω, c ∂μ) at k
  rw [integral_sub h2 h,integral_const_mul,integral_const] at k
  simpa using k

theorem zero_count {f : Ω → ℝ} (hf : Integrable f μ)
    (h2 : Integrable (fun x => (f x)^2) μ)
    (hs : MeasurableSet {x | f x = 0})
    {n p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (mean : ∫ x, f x ∂μ = n*p)
    (second : ∫ x, (f x)^2 ∂μ = n*p*(1-p) + (n*p)^2) :
    μ.real {x | f x = 0} ≤ (1-p)/(n*p) := by
  have h := bill hf h2 hs ((n*p)^2) (2*(n*p)) (fun x => by
    by_cases hx : f x = 0
    · simp [hx]
    rw [Set.indicator_of_notMem (show x ∉ {x | f x = 0} from hx)]
    nlinarith [sq_nonneg (f x-n*p)])
  rw [mean,second] at h
  rw [le_div_iff₀ (mul_pos hn hp)]
  apply (mul_le_mul_iff_left₀ (mul_pos hn hp)).mp
  linarith

omit [IsProbabilityMeasure μ] in
/-- The first two moments of a sum from the supplied diagonal and
    off-diagonal probabilities. No independence of triples is imposed. -/
theorem binary_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) {p : ℝ}
    (hx : ∀ i, Integrable (X i) μ)
    (hxx : ∀ i j, Integrable (fun w => X i w * X j w) μ)
    (means : ∀ i, ∫ w, X i w ∂μ = p)
    (pairs : ∀ i j, ∫ w, X i w * X j w ∂μ = if i=j then p else p*p) :
    let n : ℝ := Fintype.card ι
    (∫ w, ∑ i, X i w ∂μ) = n*p ∧
    (∫ w, (∑ i, X i w)^2 ∂μ) = n*p*(1-p)+(n*p)^2 := by
  have row : ∀ i, Integrable (fun w => ∑ j, X i w * X j w) μ :=
    fun i => integrable_finsetSum _ (fun j _ => hxx i j)
  dsimp only
  constructor
  · rw [integral_finsetSum _ (fun i _ => hx i)]
    simp [means]
  have e : (fun w => (∑ i, X i w)^2) = fun w => ∑ i, ∑ j, X i w * X j w := by
    funext w
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [e,integral_finsetSum _ (fun i _ => row i)]
  have hv : ∀ i, (∫ w, ∑ j, X i w * X j w ∂μ) = (Fintype.card ι : ℝ)*(p*p)+(p-p*p) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hxx i j)]
    have ep : ∀ j, (∫ w, X i w * X j w ∂μ) = p*p+(if i=j then p-p*p else 0) := by
      intro j; rw [pairs]; split <;> ring
    simp [ep,Finset.sum_add_distrib]
  simp only [hv,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem bill_nonneg (K k : ℕ) :
    0 ≤ ((K:ℝ)-k)*(K-k-1 : ℝ) := by
  rcases le_or_gt K k with h|h
  · have t : (K:ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have t : (k:ℝ)+1 ≤ K := by exact_mod_cast h
  exact mul_nonneg (by linarith) (by linarith)

theorem endpoint_bound {K : Ω → ℕ} (hf : Integrable (fun x => (K x:ℝ)) μ)
    (h2 : Integrable (fun x => (K x:ℝ)^2) μ) (hs : MeasurableSet {x | K x = 0})
    {k : ℕ} (hk : 0 < k) {b t : ℝ} (first : ∫ x, (K x:ℝ) ∂μ = b)
    (second : ∫ x, (K x:ℝ)^2 ∂μ = b*t) :
    μ.real {x | K x = 0} ≤ 1-b*(2*k+1-t)/(k*(k+1)) := by
  have h := bill hf h2 hs (k*(k+1) : ℝ) (2*k+1) (fun x => by
    by_cases hx : K x = 0
    · simp [hx]
    rw [Set.indicator_of_notMem (show x ∉ {x | K x = 0} from hx)]
    nlinarith [bill_nonneg (K x) k])
  rw [first,second] at h
  rw [le_sub_iff_add_le,←le_sub_iff_add_le'] 
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem endpoint_masses {k μ₁ t : ℝ} (hk : 0 < k) :
    let a := μ₁*(k+1-t)/k
    let b := μ₁*(t-k)/(k+1)
    1-a-b = 1-μ₁*(2*k+1-t)/(k*(k+1)) ∧
    k*a+(k+1)*b = μ₁ ∧ k^2*a+(k+1)^2*b = μ₁*t := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end GaussianGroups
