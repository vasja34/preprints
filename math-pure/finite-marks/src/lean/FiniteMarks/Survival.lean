module

public import FiniteMarks.Formula

@[expose] public section
noncomputable section
namespace FiniteMarks

open Filter Topology
variable {ι : Type*}

theorem surviving_part (s : Finset ι) (t : ι → ℝ)
    (mass : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1-t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have small : ∀ j ∈ s, 0 ≤ t j ∧ t j ≤ 1 :=
      fun j hj => mass j (Finset.mem_insert_of_mem hj)
    have k := mass i (Finset.mem_insert_self i s)
    have p := Finset.sum_nonneg (s:=s) (f:=t) (fun j hj => (small j hj).1)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    linarith [mul_le_mul_of_nonneg_left (ih small) (sub_nonneg.mpr k.2),mul_nonneg k.1 p]

theorem transmitted (s : Finset ι) (t : ι → ℝ) {signal used : ℝ}
    (mass : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) (cap : ∑ i ∈ s, t i ≤ used)
    (positive : 0 ≤ signal) :
    (1-used)*signal ≤ signal * ∏ i ∈ s, (1-t i) := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub le_rfl cap).trans (surviving_part s t mass)) positive

theorem tall_hat {b h r : ℝ} (pos : 0 < b) (probe : 0 ≤ r) (tall : 1/2 ≤ h) :
    b*r/2 ≤ b^2*(h/b)*r := by
  have eq : b^2*(h/b) = b*h := by field_simp
  rw [eq]
  linarith [mul_le_mul_of_nonneg_right tall (mul_nonneg pos.le probe)]

theorem product_signal (s : Finset ι) (t : ι → ℝ) {b h r : ℝ}
    (pos : 0 < b) (probe : 0 ≤ r) (tall : 1/2 ≤ h)
    (mass : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) (cap : ∑ i ∈ s, t i ≤ 1/4) :
    3/8 * b*r ≤ b^2*(h/b)*r * ∏ i ∈ s, (1-t i) := by
  have a := tall_hat pos probe tall
  have p : 0 ≤ b^2*(h/b)*r := le_trans (by positivity) a
  linarith [transmitted s t mass cap p]

theorem take_fixed_depth (f : ℕ → ℝ) {low limit : ℝ}
    (h : ∀ᶠ n in atTop, low ≤ f n) (t : Tendsto f atTop (𝓝 limit)) :
    low ≤ limit := ge_of_tendsto t h

def escapes (d : ℕ → ℝ) := ∀ M : ℝ, ∃ k, M < d k

theorem divergent (d : ℕ → ℝ) (b : ℕ → ℝ) (k : ℕ → ℕ)
    {r : ℝ} (probe : 0 < r) (grow : Tendsto b atTop atTop)
    (late : ∀ᶠ n in atTop, 3/8*b n*r ≤ d (k n)) : escapes d := by
  intro M
  obtain ⟨n,hn,hb⟩ := (late.and (grow.eventually (eventually_gt_atTop (8*M/(3*r))))).exists
  exact ⟨k n, by linarith [(div_lt_iff₀ (by positivity : 0 < 3*r)).mp hb]⟩

theorem no_cap {d : ℕ → ℝ} (out : escapes d) :
    ¬∃ M : ℝ, ∀ k, d k ≤ M := by
  rintro ⟨M,all⟩
  obtain ⟨k,b⟩ := out M
  exact b.not_ge (all k)

theorem contraction_iteration {t δ : ℕ → ℝ}
    (init : δ 0 = 0) (step : ∀ n, δ (n+1) ≤ δ n + 2*t n) (n : ℕ) :
    δ n ≤ 2 * ∑ i ∈ Finset.range n, t i := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [step n]

end FiniteMarks
