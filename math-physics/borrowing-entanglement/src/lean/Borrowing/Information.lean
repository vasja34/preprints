module

public import Borrowing.Compact

@[expose] public section

/-! Higher moments of information detect the first unmatched order. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {m n : ℕ}

def moment (p : Spectrum m) (k : ℕ) := ∑ j, p j * (-log (p j))^k
def agrees (k : ℕ) (r p : Spectrum m) := ∀ j, j < k → moment r j = moment p j
def listMoment (u : Fin n → ℝ) (k : ℕ) := mean u (fun t => t^k)

theorem moment_zero (p : Spectrum m) : moment p 0 = 1 := by simp [moment,p.unit]

theorem moment_one (p : Spectrum m) : moment p 1 = entropy p := by simp [moment,entropy]

theorem agrees_one (r p : Spectrum m) : agrees 1 r p := by
  intro j hj
  rw [show j=0 by omega,moment_zero,moment_zero]

theorem agrees_two (r p : Spectrum m) : agrees 2 r p ↔ entropy r = entropy p := by
  constructor
  · intro h; simpa only [moment_one] using h 1 (by decide)
  · intro h j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rw [moment_zero,moment_zero]
    · rw [moment_one,moment_one,h]

theorem shifted_moment (x : ℝ) (p : Spectrum m) (k : ℕ) :
    ∑ j, p j * (x+ -log (p j))^k =
      ∑ a ∈ range (k+1), moment p a * x^(k-a) * (k.choose a:ℝ) := by
  simp_rw [add_comm x,add_pow,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [moment,sum_mul,mul_assoc]

theorem cancel_shift (x : ℝ) {r p : Spectrum m} {k : ℕ} (h : agrees k r p) :
    (∑ j, p j * (x+ -log (p j))^k) - (∑ j, r j * (x+ -log (r j))^k)
      = moment p k - moment r k := by
  rw [shifted_moment,shifted_moment,sum_range_succ,sum_range_succ]
  have he : (∑ a ∈ range k, moment p a * x^(k-a) * (k.choose a:ℝ)) =
      ∑ a ∈ range k, moment r a * x^(k-a) * (k.choose a:ℝ) :=
    sum_congr rfl fun a ha => by rw [h a (mem_range.mp ha)]
  simp [he]

theorem cancel_product (w : Catalyst n) {r p : Spectrum m} {k : ℕ} (h : agrees k r p) :
    listMoment (branch w p) k - listMoment (branch w r) k = moment p k - moment r k := by
  rw [listMoment,listMoment,mean_branch,mean_branch,← sum_sub_distrib]
  calc
    _ = ∑ i, w i^2*(moment p k - moment r k) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← cancel_shift (info (w i)) h,mul_sub,mul_sum,mul_sum]
      simp only [mul_assoc]
    _ = _ := by rw [← sum_mul,w.unit,one_mul]

theorem power_increment {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (k : ℕ) :
    y^k-x^k ≤ k*(1+y)^k*(y-x) := by
  have hy := hx.trans h
  rw [← geom_sum₂_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h)
  have he : ∀ i ∈ range k, y^i*x^(k-1-i) ≤ (1+y)^k := by
    intro i hi
    have hi' := mem_range.mp hi
    have h1 := pow_le_pow_left₀ hy (show y ≤ 1+y by linarith) i
    have h2 := pow_le_pow_left₀ hx (show x ≤ 1+y by linarith) (k-1-i)
    apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum he

end Borrowing
