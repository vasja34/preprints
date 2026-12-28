module

public import CommonFactors.Strips

@[expose] public section
noncomputable section
namespace CommonFactors

open ArithmeticProofFramework ArithmeticProofFramework.RealValuedLattice

variable {L : Type*} [CompleteRankLattice L]

/-- A strip family with disjoint interiors and possible touching endpoints. -/
def ordered : ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | a, (s,t) :: tail => a ≤ s ∧ s ≤ t ∧ ordered t tail

def total (f : ℝ → ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (s,t) :: tail => f s t + total f tail

def size (xs : List (ℝ × ℝ)) : ℝ := total (fun s t => t-s) xs

/-- A telescoping estimate. Disjointness ensures the budget is paid only once. -/
theorem ordered_sum (K W : L) (Y : ℝ → L) (h : K ≤ W) (hy : Monotone Y)
    (a : ℝ) (xs : List (ℝ × ℝ)) (hs : ordered a xs) :
    total (fun s t => (val (W ⊓ Y t)-val (K ⊓ Y t)) -
      (val (W ⊓ Y s)-val (K ⊓ Y s))) xs ≤
      (val W-val K) - (val (W ⊓ Y a)-val (K ⊓ Y a)) := by
  induction xs generalizing a with
  | nil =>
    simp only [total]
    exact sub_nonneg.mpr (terminal_deficit K W (Y a) h)
  | cons z tail ih =>
    obtain ⟨s,t⟩ := z
    obtain ⟨left,_,rest⟩ := hs
    simp only [total]
    linarith [ih t rest, increasing_deficit K W (Y a) (Y s) h (hy left)]

def increment (K : L) (Y : ℝ → L) (s t : ℝ) : ℝ := val (K ⊓ Y t)-val (K ⊓ Y s)

theorem book (K W : L) (Y : ℝ → L) (p : ℝ) (xs : List (ℝ × ℝ))
    (hw : ∀ z ∈ xs, val (W ⊓ Y z.1) = p*z.1 ∧ val (W ⊓ Y z.2) = p*z.2) :
    p*size xs - total (increment K Y) xs =
      total (fun s t => (val (W ⊓ Y t)-val (K ⊓ Y t)) -
        (val (W ⊓ Y s)-val (K ⊓ Y s))) xs := by
  induction xs with
  | nil => simp [size,total]
  | cons z tail ih =>
    obtain ⟨s,t⟩ := z
    have j := ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))
    obtain ⟨hl,hr⟩ := hw (s,t) List.mem_cons_self
    simp only at hl hr
    simp only [size, total, increment] at j ⊢
    rw [hl,hr]
    linarith

theorem sum_cost (f g r : ℝ → ℝ → ℝ) (xs : List (ℝ × ℝ))
    (hf : ∀ z ∈ xs, f z.1 z.2 ≤ g z.1 z.2 + r z.1 z.2) :
    total f xs ≤ total g xs + total r xs := by
  induction xs with
  | nil => simp [total]
  | cons z tail ih =>
    obtain ⟨s,t⟩ := z
    have j := ih (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    have k := hf (s,t) List.mem_cons_self
    simp only [total] at k ⊢
    linarith

/-- The scalar chart enters only via the single aggregate inequality 'events'. -/
theorem strip_budget (K W : L) (Y : ℝ → L) (p a b c : ℝ)
    (g r : ℝ → ℝ → ℝ) (xs : List (ℝ × ℝ))
    (h : K ≤ W) (hy : Monotone Y) (hs : ordered a xs)
    (hw : ∀ z ∈ xs, val (W ⊓ Y z.1) = p*z.1 ∧ val (W ⊓ Y z.2) = p*z.2)
    (hstrip : ∀ z ∈ xs, increment K Y z.1 z.2 ≤ g z.1 z.2 + r z.1 z.2)
    (events : total g xs ≤ b + size xs*c) :
    p * size xs ≤ (val W-val K) + b + size xs*c + total r xs := by
  have step := ordered_sum K W Y h hy a xs hs
  rw [← book K W Y p xs hw] at step
  have core := strict.monotone (inf_le_inf_right (Y a) h)
  linarith [sum_cost _ _ _ _ hstrip]

theorem small_set (p area h b c r : ℝ) (ha : 0 ≤ area) (hc : c ≤ p/2)
    (hs : p*area ≤ h+b+area*c+r) : (p/2)*area ≤ h+b+r := by
  linarith [mul_le_mul_of_nonneg_left hc ha]

theorem null_test (p a : ℝ) (hp : 0 < p) (ha : 0 ≤ a)
    (h : ∀ ε : ℝ, 0 < ε → (p/2)*a ≤ ε) : a = 0 := by
  by_contra hn
  have pos : 0 < (p/2)*a := mul_pos (by linarith) (lt_of_le_of_ne ha (Ne.symm hn))
  linarith [h (p*a/4) (by linarith)]

theorem global_bound (x y z e t A : ℝ) (h : A ≤ x + y) (ht : 0 < t)
    (hx : x*t ≤ z) (hy : y ≤ t*e) (balance : t^2*e = z) :
    A ≤ 2*t*e := by
  apply le_of_mul_le_mul_right _ ht
  linarith [mul_le_mul_of_nonneg_right h ht.le, mul_le_mul_of_nonneg_right hy ht.le]

/-- Pack intervals of common length r with a small right-endpoint cost.
The coefficient C accounts for the fixed common core and the event estimate. -/
theorem packing (p N C r z : ℝ) (hp : 0 < p) (hn : 0 ≤ N)
    (hr : 0 < r) (hz : z ≤ p*r/4) (bound : (p/2)*(N*r) ≤ C*r + N*z) :
    N ≤ 4*C/p := by
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ hr
  linarith [mul_le_mul_of_nonneg_left hz hn]

/-- Equal normal-coordinate widths, with lower bounds a_i on the mean densities,
give a weighted count. The limiting mean-density argument is analytic. -/
theorem weighted_count (p d mass C a : ℝ) (hp : 0 < p) (hd : 0 < d)
    (cover : a*d ≤ mass) (bound : (p/2)*mass ≤ C*d) : a ≤ 2*C/p := by
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ hd
  linarith [mul_le_mul_of_nonneg_left cover hp.le]

end CommonFactors
