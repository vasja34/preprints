module

public import Borrowing.Caps

@[expose] public section

/-! Center after clipping to preserve the weighted sum, including at very small probabilities. -/
noncomputable section
namespace Borrowing
open Real Filter Finset
variable {n m : ℕ} {t : ℝ} (p : Spectrum m)

theorem clipped_range (j : Fin m) (h : 0 ≤ edge n t) :
    0 ≤ clipped n (-log (p j)) t ∧ clipped n (-log (p j)) t ≤ edge n t/64 :=
  ⟨le_min (info_nonneg (p.nonneg j) (p.le_one j)) (by positivity),min_le_right _ _⟩

theorem mean_range (h : 0 ≤ edge n t) :
    0 ≤ cappedMean n p t ∧ cappedMean n p t ≤ edge n t/64 := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (p.nonneg i) (clipped_range p i h).1),?_⟩
  unfold cappedMean
  apply (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (clipped_range p i h).2 (p.nonneg i)).trans
  rw [← sum_mul,p.unit,one_mul]

theorem mean_entropy (n : ℕ) (t : ℝ) : cappedMean n p t ≤ entropy p :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (p.nonneg j)

theorem cap_size (j : Fin m) (h : 0 ≤ edge n t) : |capDiff n p j t| ≤ edge n t/64 := by
  obtain ⟨h1,h2⟩ := mean_range p h
  obtain ⟨h3,h4⟩ := clipped_range p j h
  rw [capDiff,abs_le]
  constructor <;> linarith

theorem cap_information (j : Fin m) (h : 0 ≤ edge n t) :
    |capDiff n p j t| ≤ entropy p + -log (p j) := by
  rw [capDiff]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (mean_range p h).1,abs_of_nonneg (clipped_range p j h).1]
  exact add_le_add (mean_entropy p _ _) (min_le_left _ _)

theorem cap_centered (n : ℕ) (t : ℝ) : ∑ j, p j * capDiff n p j t = 0 := by
  simp only [capDiff,mul_sub,sum_sub_distrib,← sum_mul,p.unit,one_mul,cappedMean,sub_self]

theorem cap_regular (n : ℕ) (j : Fin m) :
    ∀ᶠ t in cofinite, ∃ d, HasDerivAt (capDiff n p j) d t ∧ |d| ≤ 2/64 := by
  have hall : ∀ᶠ t in cofinite, ∀ i, ∃ d, HasDerivAt (clipped n (-log (p i))) d t ∧
      |d| ≤ 1/64 := eventually_all.mpr fun i => clipped_regular n _
  filter_upwards [hall] with t ht
  choose d hd hb using ht
  have he : HasDerivAt (cappedMean n p) (∑ i, p i*d i) t :=
    HasDerivAt.fun_sum fun i _ => (hd i).const_mul _
  refine ⟨_,he.sub (hd j),?_⟩
  apply (abs_sub _ _).trans
  have hh : |∑ i, p i*d i| ≤ 1/64 := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h (i) : |p i*d i| ≤ p i*(1/64) := by
      rw [abs_mul,abs_of_nonneg (p.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hb i) (p.nonneg _)
    apply (sum_le_sum (s:=univ) fun i _ => h i).trans
    rw [← sum_mul,p.unit,one_mul]
  linarith only [hh,hb j]

theorem clip_error (n : ℕ) (t h : ℝ) :
    (h-clipped n h t)*edge n t ≤ 64*h^2 := by
  unfold clipped
  rcases le_total h (edge n t/64) with h'|h'
  · rw [min_eq_left h',sub_self,zero_mul]
    positivity
  rw [min_eq_right h']
  nlinarith only [sq_nonneg (edge n t - 32*h),sq_nonneg h]

theorem capped_tail (n : ℕ) (t : ℝ) :
    (entropy p - cappedMean n p t)*edge n t ≤ 128*m := by
  rw [entropy,cappedMean,← sum_sub_distrib,sum_mul]
  have h (i : Fin m) :
      (p i * -log (p i) - p i * clipped n (-log (p i)) t)*edge n t ≤ 128 := by
    rw [← mul_sub,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (clip_error n t _) (p.nonneg i)).trans
      (by linarith only [info_square (p.nonneg i) (p.le_one i)])
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

end Borrowing
