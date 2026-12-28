module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace MessageCurve

/-- The variables σ, m, b, c are expectations of squared distances. -/
theorem mean_step (k σ m b c : ℝ) (hk : 0 ≤ k)
    (variational : σ + m ≤ b)
    (convex : (k+1)^2*c ≤ k*(k+1)*m+(k+1)*σ-k*b) :
    (k+1)^2*c ≤ k^2*m + σ := by
  nlinarith [mul_le_mul_of_nonneg_left variational hk]

theorem mean_rate (m : ℕ → ℝ) (σ : ℝ) (first : m 1 = σ)
    (step : ∀ k : ℕ, 1 ≤ k → ((k:ℝ)+1)^2*m (k+1) ≤ (k:ℝ)^2*m k+σ)
    (j : ℕ) (hj : 1 ≤ j) : (j:ℝ)^2*m j ≤ j*σ := by
  induction j, hj using Nat.le_induction with
  | base => simp [first]
  | succ j hj ih =>
    rw [Nat.cast_succ]
    linarith [step j hj]

theorem lip (d e : ℝ) (he : 0 ≤ e) (h : d^2 ≤ d*e) :
    d ≤ e := by nlinarith

theorem bracket (u v a b d l : ℝ) (conv1 : 2*a ≤ v-u)
    (conv2 : v-u ≤ 2*b) (cross : b-a ≤ d*l)
    (hd : d ≤ l) (hl : 0 ≤ l) : 0 ≤ v-u-2*a ∧ v-u-2*a ≤ 2*l^2 := by
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right hd hl]

variable {ι : Type*}

def dot (s : Finset ι) (w a : ι → ℝ) := ∑ i ∈ s, w i*a i

theorem touch (s : Finset ι) (w a p : ι → ℝ)
    (tight : ∀ i ∈ s, w i * (p i-a i) = 0) : dot s w a = dot s w p := by
  exact Finset.sum_congr rfl fun i hi => by linarith [tight i hi]

/-- Dual evidence gives a sharp quotient without differentiating a maximum in Lean. -/
theorem quotient (s : Finset ι) (v a p : ι → ℝ) (z u : ℝ)
    (vpos : ∀ i ∈ s, 0 ≤ v i) (apos : ∀ i ∈ s, 0 ≤ a i)
    (above : ∀ i ∈ s, a i ≤ p i) (zpos : 0 < z)
    (certificate : dot s v p ^ 2 ≤ z*u) :
    dot s v a ^ 2/z ≤ u := by
  have hpos : 0 ≤ dot s v a :=
    Finset.sum_nonneg fun i hi => mul_nonneg (vpos i hi) (apos i hi)
  have hle : dot s v a ≤ dot s v p :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (above i hi) (vpos i hi)
  rw [div_le_iff₀ zpos, mul_comm u z]
  exact le_trans (by nlinarith : dot s v a ^ 2 ≤ dot s v p ^ 2) certificate

theorem contact_rate (s : Finset ι) (w a p : ι → ℝ) (z : ℝ) (hp : 0 < z)
    (tight : ∀ i ∈ s, w i * (p i-a i) = 0) (eq : dot s w p = z) :
    dot s w a ^ 2/z = z ∧ 2*dot s w a-z = z := by
  rw [touch s w a p tight,eq]
  constructor
  · field_simp
  · ring

theorem layer_loss (s : Finset ι) (l r : ι → ℝ) (m : ℝ) :
    (∑ i ∈ s, l i * (r i-m)^2) =
    (∑ i ∈ s, l i * r i^2) - 2*m*dot s l r + m^2*(∑ i ∈ s, l i) := by
  unfold dot
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem balanced (s : Finset ι) (l r : ι → ℝ)
    (positive : ∀ i ∈ s, 0 < l i) (mass : dot s l r = ∑ i ∈ s, l i) :
    (∑ i ∈ s, l i * r i^2) = (∑ i ∈ s, l i) ↔ ∀ i ∈ s, r i = 1 := by
  constructor
  · intro e
    have z := layer_loss s l r 1
    rw [mass,e] at z
    have z' : ∑ i ∈ s, l i * (r i-1)^2 = 0 := by linarith
    have q := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (positive i hi).le (sq_nonneg (r i-1)))).mp z'
    intro i hi
    have eq := (mul_eq_zero.mp (q i hi)).resolve_left (positive i hi).ne'
    nlinarith
  · intro hr
    exact Finset.sum_congr rfl fun i hi => by rw [hr i hi]; ring

end MessageCurve
