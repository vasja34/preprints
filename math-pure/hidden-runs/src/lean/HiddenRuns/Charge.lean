module

public import HiddenRuns.Chart

@[expose] public section
noncomputable section
namespace HiddenRuns


theorem active {z r α : ℝ} (a : 0 < α) (r0 : 0 ≤ r)
    (row : r ≤ 1-α) (k : 1 ≤ z+r) (s : z*(z+r-1) = 0) :
    z+r = 1 ∧ α ≤ z ∧ z ≤ 1 := by
  have zp : 0 < z := by linarith
  have e := (mul_eq_zero.mp s).resolve_left zp.ne'
  exact ⟨by linarith,by linarith,by linarith⟩

theorem vertex_charge {x z β α k K : ℝ} (b : 0 < β) (a : 0 ≤ α) (az : α ≤ z)
    (k0 : 0 ≤ k) (kK : k ≤ K) :
    (α^2*β/(β+K))*k ≤ β*(x-z)^2 + k*x^2 := by
  have e : (β+k)*(β*(x-z)^2+k*x^2) = ((β+k)*x-β*z)^2 + β*k*z^2 := by ring
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < β+K)]
  have low := mul_le_mul_of_nonneg_left (show α^2 ≤ z^2 by nlinarith)
    (mul_nonneg b.le k0)
  have swap := mul_le_mul_of_nonneg_right (add_le_add_right kK β)
    (show 0 ≤ β*(x-z)^2 + k*x^2 by positivity)
  linarith [sq_nonneg ((β+k)*x-β*z)]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def assigned (pick : E → V) (w : E → ℝ) (i : V) : ℝ :=
  ∑ e, if pick e = i then w e else 0

theorem regroup (pick : E → V) (w : E → ℝ) (f : V → ℝ) :
    ∑ i, assigned pick w i * f i = ∑ e, w e * f (pick e) := by
  simp only [assigned, Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem total_charge (pick : E → V) (w : E → ℝ) :
    ∑ i, assigned pick w i = ∑ e, w e := by
  simpa using regroup pick w (fun _ => 1)

omit [Fintype V] in
theorem capacity (pick : E → V) (w : E → ℝ) (inc : E → Finset V)
    (p : ∀ e, pick e ∈ inc e) (w0 : ∀ e, 0 ≤ w e) (i : V) :
    assigned pick w i ≤ ∑ e, if i ∈ inc e then w e else 0 := by
  apply Finset.sum_le_sum
  intro e _
  by_cases h : pick e = i
  · subst i
    simp [p e]
  simp only [ite_eq_right h]
  split <;> simp [w0 e]

theorem occurrence_lower (pick : E → V) (w : E → ℝ) (x z : V → ℝ)
    {α β K flat change : ℝ} (b : 0 < β) (a : 0 ≤ α) (az : ∀ i, α ≤ z i)
    (w0 : ∀ e, 0 ≤ w e) (cap : ∀ i, assigned pick w i ≤ K)
    (coercive : ∑ i, β*(x i-z i)^2 ≤ flat)
    (cost : ∑ e, w e*(x (pick e))^2 ≤ change) :
    (α^2*β/(β+K))*(∑ e,w e) ≤ flat+change := by
  have g : (∑ i, (α^2*β/(β+K))*assigned pick w i) ≤
      ∑ i, (β*(x i-z i)^2 + assigned pick w i*(x i)^2) := by
    apply Finset.sum_le_sum
    intro i _
    apply vertex_charge b a (az i) _ (cap i)
    exact Finset.sum_nonneg (fun e _ => by split <;> simp [w0 e])
  rw [← Finset.mul_sum,total_charge,Finset.sum_add_distrib,regroup pick w (fun i => (x i)^2)] at g
  exact g.trans (add_le_add coercive cost)

omit [Fintype V] [DecidableEq V] in
theorem occurrence_upper {w charge : E → ℝ} {gap : ℝ}
    (c : ∀ e, charge e ≤ w e) (u : gap ≤ ∑ e, charge e) : gap ≤ ∑ e, w e :=
  u.trans (Finset.sum_le_sum (fun i _ => c i))

omit [Fintype E] [DecidableEq V] in
theorem flat_completion (x z : V → ℝ) (G : V → V → ℝ) (eq : ∀ i, ∑ j,G i j*z j = 1)
    (sym : ∀ i j, G i j = G j i) :
    (∑ i, z i) - (2*(∑ i,x i)-∑ i,∑ j,G i j*x i*x j) =
      ∑ i,∑ j, G i j*(x i-z i)*(x j-z j) := by
  have row (u : V → ℝ) : (∑ i,∑ j,G i j*u i*z j) = ∑ i,u i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j,u i*(G i j*z j) := Finset.sum_congr rfl (fun j _ => by ring)
      _ = _ := by rw [← Finset.mul_sum,eq,mul_one]
  have col : (∑ i,∑ j,G i j*z i*x j) = ∑ j,x j := by
    rw [Finset.sum_comm,← row x]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [sym i j]; ring
  have expand (i j : V) : G i j*(x i-z i)*(x j-z j) =
    G i j*x i*x j - G i j*x i*z j - G i j*z i*x j + G i j*z i*z j := by ring
  simp_rw [expand,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [row x,row z,col]
  ring

end HiddenRuns
