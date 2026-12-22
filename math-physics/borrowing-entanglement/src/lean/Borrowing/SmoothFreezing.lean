module

public import Borrowing.SmoothProduct

@[expose] public section

/-! A perturbation with bounded height may also be frozen on the sorted input. -/
noncomputable section
namespace Borrowing
open Real Finset
variable {n : ℕ} {a b u C : ℝ} {f g : ℝ → ℝ}

theorem phase_change (hb : 4 ≤ b) (x y : ℝ) :
    b*|phase b y-phase b x| ≤ |y-x| := by
  have hp : 0 < b := by linarith
  have ha : b*rate b ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    have he := coefficient_bound hb
    unfold coefficient at he
    linarith
  linarith only [mul_le_mul_of_nonneg_left (phase_lipschitz hb x y) hp.le,
    mul_le_mul_of_nonneg_right ha (abs_nonneg (y-x))]

theorem smooth_cell (hf : PhaseProbe f g C) (hb : 4 ≤ b) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    b*|u^2*f (phase b (info u))-a^2*f (phase b (info a))-2*a*f (phase b (info a))*(u-a)| ≤
    9*b*(u-a)^2+8*C*a*|u-a| := by
  let x := phase b (info a)
  let y := phase b (info u)
  have hp : 0 < b := by linarith
  have hc : 0 ≤ C := zero_le_one.trans hf.large
  have he : b*u^2*|f y-f x| ≤ 8*b*(u-a)^2+8*C*a*|u-a| := by
    rcases le_or_gt u (2*a) with hn|hr
    · have hs := mul_le_mul_of_nonneg_left (hf.change x y) (show 0 ≤ b*u^2 by positivity)
      linarith only [hs,mul_le_mul_of_nonneg_left (phase_change hb (info a) (info u))
        (show 0 ≤ C*u^2 by positivity),mul_le_mul_of_nonneg_left (nearby_info ha hu hn) hc,
        mul_nonneg hp.le (sq_nonneg (u-a))]
    · have ht : |f y-f x| ≤ 2 := by
        linarith only [(abs_sub _ _).trans (add_le_add (hf.bounded y) (hf.bounded x))]
      have hz : u^2 ≤ 4*(u-a)^2 := by
        linarith only [pow_le_pow_left₀ hu (show u ≤ 2*(u-a) by linarith) 2]
      linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ b*u^2 by positivity),
        mul_le_mul_of_nonneg_left hz hp.le,show 0 ≤ C*a*|u-a| by positivity]
  change b*|u^2*f y-a^2*f x-2*a*f x*(u-a)| ≤ _
  rw [show u^2*f y-a^2*f x-2*a*f x*(u-a) =
    f x*(u-a)^2 + u^2*(f y-f x) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le).trans
  rw [abs_mul (u^2),abs_of_nonneg (sq_nonneg u)]
  have ht := mass_factor (t:=(u-a)^2) (hf.bounded x)
  rw [abs_of_nonneg (sq_nonneg (u-a))] at ht
  linarith only [he,mul_le_mul_of_nonneg_left ht hp.le]

theorem smooth_freeze (hf : PhaseProbe f g C) (hb : 4 ≤ b)
    {u v : Fin n → ℝ} (hu : ∑ i, u i^2 = 1) (hu' : ∀ i, 0 ≤ u i) (hv' : ∀ i, 0 ≤ v i) :
    b*|b^2*(mean v (f ∘ phase b)-mean u (f ∘ phase b))-drift b u v (f ∘ phase b)| ≤
    9*(b^2*lengthOf (fun i => v i-u i))^2 + 8*C*(b^2*lengthOf (fun i => v i-u i)) := by
  let t := fun i => v i-u i
  have hp : 0 < b := by linarith
  have hc : 0 ≤ C := zero_le_one.trans hf.large
  have ht : ∑ i, u i * |t i| ≤ lengthOf t := by
    have he := (le_abs_self _).trans (length_cauchy u (fun i => |t i|))
    simpa only [lengthOf,sq_abs,hu,sqrt_one,one_mul] using he
  have h1 : b*|mean v (f ∘ phase b)-mean u (f ∘ phase b) -
      2*∑ i, u i*f (phase b (info (u i)))*t i| ≤ 9*b*lengthOf t^2 + 8*C*lengthOf t := by
    unfold mean
    rw [mul_sum (a:=2), ← sum_sub_distrib,← sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans
    rw [mul_sum,length_sq]
    have hs := sum_le_sum (s:=univ) fun i _ => smooth_cell hf hb (hu' i) (hv' i)
    simp only [mul_assoc,t,Function.comp_apply] at hs ⊢
    rw [sum_add_distrib] at hs
    apply hs.trans
    simp only [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ht hc]
  unfold drift
  rw [mul_comm 2,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  simp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg b),
    mul_le_mul_of_nonneg_right (show b^3 ≤ b^4 by
      linarith only [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ b)
        (show 0 ≤ b^3 by positivity)]) (sq_nonneg (lengthOf t))]

end Borrowing
