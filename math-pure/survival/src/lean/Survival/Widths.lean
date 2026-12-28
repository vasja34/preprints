module

public import Survival.Pairs
public import Survival.Prices

@[expose] public section
noncomputable section
namespace Survival

/-- Norm of one retained direction before the disjoint supports are normalized. -/
def retained (w H K loss : ℝ) := w*(H-K)-loss

theorem trim_bound {w h d t loss : ℝ}
    (small : loss ≤ w*t) :
    loss + (w*h - retained w h d loss) ≤ w*(d+2*t) := by
  unfold retained
  linarith

theorem normalized_coeff {B L h logp : ℝ} (p : 0 < logp) (a : 0 < h) :
    (B / (L*h*logp))*h*logp = B/L := by
  by_cases l : L = 0
  · simp [l]
  field_simp

theorem total_price {B L h logp : ℝ} (p : 0 < logp) (a : 0 < h) :
    2*(2*B/(L*h*logp))*h*logp = 4*B/L := by
  by_cases l : L = 0
  · simp [l]
  field_simp
  ring

theorem profile_price {B L h logp K : ℝ} (p : 0 < logp) (a : 0 < h) :
    B/(L*h*logp)*(3*h+2*K)*logp = 3*B/L+(B/L)*(2*K/h) := by
  by_cases l : L = 0
  · simp [l]
  field_simp

theorem cube_step (a b z : ℝ) :
    mix ((1+z)/2) a b = mix (1/2) a b + z*((b-a)/2) := by
  unfold mix
  ring

theorem reverse_fraction (z : ℝ) : (1+(-z))/2 = 1-(1+z)/2 := by ring

theorem cube_range {z : ℝ} (l : -1 ≤ z) (r : z ≤ 1) :
    0 ≤ (1+z)/2 ∧ (1+z)/2 ≤ 1 := by constructor <;> linarith

theorem agreement_loss (h d : ℝ) :
    (3*h+d)/3-(h-d) = 4*d/3 := by ring

theorem total_loss (h d : ℝ) :
    2*h/4-(h-d)/2 = d/2 := by ring

theorem disjoint_after_trim {a b k : ℕ} (endleft : k ≤ 2*a)
    (later : a ≤ b) : ¬ 2*b < k := by omega

theorem count_pure {ι : Type*} [Fintype ι] (z : ι → ℝ)
    (s : Finset ι) (pure : ∀ i ∈ s, |z i| = 1) :
    (s.card : ℝ) ≤ ∑ i, |z i| := by
  have a : ∑ i ∈ s, |z i| = (s.card : ℝ) := by
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := Finset.sum_congr rfl pure
      _ = _ := by simp
  rw [← a]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => abs_nonneg (z i))

theorem antipodal_bound {B L m total r err : ℝ}
    (b : 0 ≤ B) (l : 0 < L) (pure : L-(m-1) ≤ total)
    (dist : (B/L)*total - err ≤ r) :
    B*(1-(m-1)/L)-err ≤ r := by
  have h := mul_le_mul_of_nonneg_left pure (div_nonneg b l.le)
  have e : B*(1-(m-1)/L) = B/L*(L-(m-1)) := by field_simp
  rw [e]
  linarith

theorem common_output {V : Type*} [NormedAddCommGroup V] (x y a : V) :
    ‖x-y‖/2 ≤ max ‖x-a‖ ‖y-a‖ := by
  have t := norm_sub_le_norm_sub_add_norm_sub x a y
  rw [norm_sub_rev a y] at t
  linarith [le_max_left ‖x-a‖ ‖y-a‖,le_max_right ‖x-a‖ ‖y-a‖]


end Survival
