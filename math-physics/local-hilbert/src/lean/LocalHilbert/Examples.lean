module

public import LocalHilbert.Recognition
public import LocalHilbert.Distortion

/-! Exact arithmetic underlying the hand checks in the paper and companion. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open SymplecticTomography

def reply (s d : ℝ) := (s+1-d)/2

theorem from_distance {X : Type} [MetricSpace X] [RadialMetricAction X] {e : X}
    (he : radius e ^ 2 = 1) (x : X) :
    conePairing x e = reply (radius x ^ 2) (dist x e ^ 2) := by
  rw [conePairing,he,reply]

theorem signed_control (w : ℝ) :
    reply (25+w) (20+w) = 3 ∧ reply (25+w) (32+w) = -3 ∧
    reply (25+w) (18+w) = 4 ∧ reply (25+w) (34+w) = -4 ∧
    (25+w)-(reply (25+w) (20+w))^2-(reply (25+w) (18+w))^2 = w := by
  unfold reply
  refine ⟨by ring,by ring,by ring,by ring,by ring⟩

theorem reject_control : reply 25 20 + reply 25 34 ≠ 0 ∧
    25-(reply 25 20)^2-(reply 25 18)^2 = 0 := by norm_num [reply]

theorem matching_values :
    ratio 1 = 1 ∧ ratio 2 = 2 ∧ ratio 3 = 14/5 ∧ ratio 4 = 10/3 ∧
    weight 2 = 6 ∧ threshold 2 = 3 ∧ loss 2 = 4/3 ∧
    factor (Fin 4) 4 = 30/13 := by
  norm_num [ratio,weight,threshold,loss,factor,width,size]

theorem order_two_branches (A B : Mat 2) (h : rank B = 1) :
    dist (model (A+B)) (model A)^2 = if tr B = 1 then 1 else 2/3 := by
  rw [model_step _ _ h]
  norm_num [size]

theorem pointwise_failure :
    ∃ f : Mat 2 → ℝ, Short f 1 ∧ ratio 2 < dist (f (0+1)) (f 0)^2 := by
  let f (B : Mat 2) : ℝ := if B = 0 then 0 else if B = 1 then 2 else 1
  have hr : (1:Mat 2) ≠ 0 := fun h => by
    have he := (rank_zero _).mpr h
    rw [rank_id] at he
    contradiction
  refine ⟨f,?_,?_⟩
  · intro A X hx
    have h₀ : X ≠ 1 := fun h => by rw [h,rank_id] at hx; contradiction
    have h₁ : A+X = 1 → A ≠ 0 := by
      intro e h
      exact h₀ (by simpa [h] using e)
    have h₂ : A+X = 0 → A ≠ 1 := by
      intro e h
      apply h₀
      exact (eq_neg_of_add_eq_zero_right e).trans ((neg_vec _).trans h)
    unfold f
    split_ifs <;> norm_num [Real.dist_eq] <;> grind
  · simp [f,hr,matching_values.2.1]
    norm_num


/-- The missing amount is four times the squared distance between the two diagonal midpoints. -/
theorem four_cards {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b c d : H) :
    dist a b ^ 2 + dist a c ^ 2 + dist d b ^ 2 + dist d c ^ 2 =
      dist a d ^ 2 + dist b c ^ 2 + ‖a+d-(b+c)‖ ^ 2 := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_sub_left,
    inner_add_right, inner_sub_right]
  ring

theorem two_diagonals {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b c d : H)
    (s : ℝ) (hab : dist a b ^ 2 ≤ s) (hac : dist a c ^ 2 ≤ s)
    (hdb : dist d b ^ 2 ≤ s) (hdc : dist d c ^ 2 ≤ s) :
    dist a d ^ 2 ≤ 2*s ∨ dist b c ^ 2 ≤ 2*s := by
  by_contra! h
  linarith only [hab,hac,hdb,hdc,h.1,h.2,four_cards a b c d,sq_nonneg ‖a+d-(b+c)‖]

theorem reply_error {s t a b e : ℝ} (hs : |s-t| ≤ e) (ha : |a-b| ≤ e) :
    |reply s a - reply t b| ≤ e := by
  unfold reply
  rw [abs_le] at *
  constructor <;> linarith

theorem balance_error {x y a b e : ℝ} (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) (h : x+y = 0) :
    |a+b| ≤ 2*e := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

theorem square_error {x a e : ℝ} (hx : |x-a| ≤ e) :
    |x^2 - a^2| ≤ 2*e*|a|+e^2 := by
  calc
    _ = |2*(x-a)*a+(x-a)^2| := by congr 1; ring
    _ ≤ |2*(x-a)*a| + |(x-a)^2| := abs_add_le _ _
    _ = 2 * |x-a| * |a| + |x-a|^2 := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
    _ ≤ _ := by gcongr

theorem residual_error {n : ℕ} (x a : Fin n → ℝ) {s t e : ℝ} (hs : |s-t| ≤ e)
    (hx : ∀ i, |x i - a i| ≤ e) :
    |(s-∑ i, x i^2) - (t-∑ i, a i^2)| ≤ e + 2*e*(∑ i, |a i|) + n*e^2 := by
  have h : |∑ i, (x i^2 - a i^2)| ≤ ∑ i, (2*e*|a i|+e^2) :=
    (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => square_error (hx i))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [show s - ∑ i, x i^2 - (t-∑ i, a i^2) = s-t - ((∑ i,x i^2) - ∑ i,a i^2) by ring,add_assoc]
  exact (abs_sub _ _).trans (add_le_add hs h)

end LocalHilbert
