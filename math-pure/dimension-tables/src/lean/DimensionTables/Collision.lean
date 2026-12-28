module

public import ArithmeticFoundation.SubmoduleSystems.MeasuredSystems.RealValuedLattice

@[expose] public section
noncomputable section
namespace DimensionTables

variable {ι : Type*} [Fintype ι]

theorem no_return {p : ℝ} (h1 : p ≤ 1) (m : ℕ) :
    (1-p)^m * (1 + m*p) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr h1) _)
    have : 0 ≤ ((m:ℝ)+1)*p^2 := by positivity
    linarith

def averaged (p : ι → ℝ) (m : ℕ) (i : ι) :=
  (1 + m*p i) / (Fintype.card ι + (m:ℝ))

theorem average_mass {p : ι → ℝ} (sum : ∑ i, p i = 1)
    (hn : 0 < (Fintype.card ι : ℝ)) (m : ℕ) :
    ∑ i, averaged p m i = 1 := by
  unfold averaged
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

theorem collision_charge {p u n : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hn : 0 < n) (m : ℕ) :
    m/(n+(m:ℝ)) * ((p*(1-u))^2 / ((1+m*p)/(n+m))) ≤
    p*(1-(1-p)^m)*(1-u) := by
  have k := no_return hp1 m
  have h : (m:ℝ)*p/(1+m*p) ≤ 1-(1-p)^m := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have a : (p*(1-u))^2 ≤ p^2*(1-u) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg p)
  calc
    _ = (m:ℝ) / (1+m*p) * (p*(1-u))^2 := by field_simp
    _ ≤ (m:ℝ) / (1+m*p) * (p^2*(1-u)) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    _ = p*(m*p/(1+m*p))*(1-u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp)
      (sub_nonneg.mpr hu1)

theorem variance_cell {a b A T : ℝ} (hb : 0 < b) :
    2*A*a - A^2*b + 2*T*|a-A*b| - T^2*b ≤ a^2/b := by
  rw [le_div_iff₀ hb]
  have h := sq_nonneg (|a-A*b|-T*b)
  nlinarith [sq_abs (a-A*b)]

theorem variance_bound (a b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (mass : ∑ i, b i = 1) {A : ℝ} (total : ∑ i, a i = A) :
    A^2 + (∑ i, |a i-A*b i|)^2 ≤ ∑ i, (a i)^2/b i := by
  let T := ∑ i, |a i-A*b i|
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => variance_cell (a := a i) (A := A) (T := T) (hb i))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,←Finset.mul_sum,
    total,mass] at h
  dsimp [T] at h
  linarith

theorem tv_cell {p u α n : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u)
    (ha : 0 ≤ α) (hn : 0 < n) (m : ℕ) :
    |p - 1/n| ≤ p*u + |p*(1-u)-(1-α)*((1+m*p)/(n+m))| +
      α*((1+m*p)/(n+m)) + m/n*(p+1/n) := by
  let b := (1+m*p)/(n+m)
  have hb : 0 ≤ b := by unfold b; positivity
  have he : b-1/n = m/(n+(m:ℝ)) * (p - 1/n) := by unfold b; field_simp; ring
  have hd : |b-1/n| ≤ m/n*(p+1/n) := by
    rw [he,abs_mul,abs_of_nonneg (show 0 ≤ m/(n+(m:ℝ)) by positivity)]
    have h := abs_sub p (1/n)
    rw [abs_of_nonneg hp,abs_of_pos (show 0 < 1/n by positivity)] at h
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hn (by simp))
      h (abs_nonneg _) (by positivity)
  have q : |p*(1-u)-b| ≤ |p*(1-u)-(1-α)*b| + α*b := by
    have k := abs_sub_le (p*(1-u)) ((1-α)*b) b
    rwa [show (1-α)*b-b = -(α*b) by ring,abs_neg,abs_of_nonneg (mul_nonneg ha hb)] at k
  have r := abs_sub_le p (p*(1-u)) (1/n)
  rw [show p-p*(1-u) = p*u by ring,abs_of_nonneg (mul_nonneg hp hu)] at r
  change _ ≤ p*u + |p*(1-u)-(1-α)*b| + α*b + _
  linarith [abs_sub_le (p*(1-u)) b (1/n)]

/-- The missing-mass lower bound including its nonuniformity penalty. -/
theorem collision_square (p u : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (sum : ∑ i, p i = 1)
    {n α : ℝ} (hn : 0 < n) (card : (Fintype.card ι : ℝ) = n)
    (weight : ∑ i, p i*u i = α) (m : ℕ) :
    m/(n+(m:ℝ)) * ((1-α)^2 + max ((∑ i, |p i - 1/n|)-2*α-2*m/n) 0 ^ 2) ≤
      ∑ i, p i*(1-(1-p i)^m)*(1-u i) := by
  let a := fun i => p i*(1-u i)
  let b := averaged p m
  have hb : ∀ i, 0 < b i := by
    intro i
    have h := (hp i).1
    unfold b averaged; rw [card]; positivity
  have hα : 0 ≤ α := weight ▸ Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).1 (hu i).1)
  have ha : ∑ i, a i = 1-α := by
    simp only [a,mul_sub,mul_one,Finset.sum_sub_distrib,sum,weight]
  have mb : ∑ i, b i = 1 := average_mass sum (by rwa [card]) m
  have total : ∑ _ : ι, 1/n = (1:ℝ) := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card]
    field_simp
  have tv : ∑ i, |p i-1/n| ≤ 2*α + (∑ i, |a i-(1-α)*b i|) + 2*m/n := by
    have k : ∑ i, |p i-1/n| ≤
        ∑ i, (p i*u i + |a i-(1-α)*b i| + α*b i + m/n*(p i+1/n)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold a b averaged
      rw [card]
      exact tv_cell (hp i).1 (hu i).1 hα hn m
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, weight, mb,sum,total] at k
    exact k.trans_eq (by ring)
  have pos : 0 ≤ ∑ i, |a i-(1-α)*b i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have small : max ((∑ i, |p i - 1/n|)-2*α-2*m/n) 0 ≤ ∑ i, |a i-(1-α)*b i| :=
    max_le (by linarith) pos
  have val := add_le_add_right (pow_le_pow_left₀ (le_max_right _ _) small 2) ((1-α)^2)
  have cmp := mul_le_mul_of_nonneg_left ((show (1-α)^2 + _ ≤ _ from val).trans
    (variance_bound a b hb mb ha)) (show 0 ≤ m/(n+(m:ℝ)) by positivity)
  apply le_trans cmp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  unfold a b averaged
  rw [card]
  exact collision_charge (hp i).1 (hp i).2 (hu i).1 (hu i).2 hn m

theorem linear_cell {p u n : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u)
    (hu1 : u ≤ 1) (hn : 0 < n) (m : ℕ) :
    m/(n+(m:ℝ)) * (p*(1-u) - |p-1/n|) ≤ p*(1-(1-p)^m)*(1-u) := by
  have h : (m:ℝ)*p/(1+m*p) ≤ 1-(1-p)^m := by
    rw [div_le_iff₀ (by positivity)]
    linarith [no_return hp1 m]
  have bound : p*(1-u)*(1-n*p) ≤ |p-1/n| := by
    rcases le_total (n*p) 1 with hnp|hnp
    · have l : p*(1-u) ≤ 1/n := by
        refine (mul_le_of_le_one_right hp (by linarith : 1-u ≤ 1)).trans ?_
        rw [le_div_iff₀ hn, mul_comm]; exact hnp
      calc
        _ ≤ 1/n*(1-n*p) := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hnp)
        _ = -(p-1/n) := by field_simp; ring
        _ ≤ _ := neg_le_abs _
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (sub_nonneg.mpr hu1))
        (sub_nonpos.mpr hnp)).trans (abs_nonneg _)
  have k : p*(1-u)-|p-1/n| ≤ p*(1-u)*((n+m)*p/(1+m*p)) := by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (p-1/n)) (mul_nonneg (Nat.cast_nonneg m) hp)]
  calc
    _ ≤ m/(n+(m:ℝ)) * (p*(1-u)*((n+m)*p/(1+m*p))) :=
      mul_le_mul_of_nonneg_left k (by positivity)
    _ = p*(m*p/(1+m*p))*(1-u) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hp)
      (sub_nonneg.mpr hu1)

theorem collision_linear (p u : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (sum : ∑ i, p i = 1)
    {n : ℝ} (hn : 0 < n) (m : ℕ) :
    m/(n+(m:ℝ)) * (1 - (∑ i, p i*u i) - ∑ i, |p i-1/n|) ≤
      ∑ i, p i*(1-(1-p i)^m)*(1-u i) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => linear_cell (hp i).1 (hp i).2 (hu i).1 (hu i).2 hn m)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h
  have eq : (∑ i, p i*(1-u i)) = 1 - ∑ i, p i*u i := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sum]
  rwa [eq] at h

end DimensionTables
