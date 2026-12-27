module

public import LocalHilbert.Counting

/-! The idempotent rank-one moves suffice. The unconditioned
rank-one mean gives a different comparison. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ}

def weight (k : ℕ) := size k * (size k - 1) / 2
def threshold (k : ℕ) := size k * (size k + 2) / 8
def ratio (k : ℕ) := 4*(size k-1)/(size k+2)

theorem threshold_pos (k : ℕ) : 0 < threshold k := by
  have := size_pos k
  unfold threshold
  positivity

theorem ratio_lt (k : ℕ) : ratio k < 4 := by
  have := size_pos k
  rw [ratio,div_lt_iff₀ (by positivity)]
  linarith

theorem ratio_mul (k : ℕ) : ratio k * threshold k = weight k := by
  have := size_pos k
  unfold ratio weight threshold
  field_simp
  ring

theorem dyad_step {u : Vec k} {v : Form k} (h : v u = 1) :
    rank (dyad u v) = 1 ∧ dyad u v * dyad u v = dyad u v := by
  constructor
  · exact rank_dyad (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,act,act,map_smul,h,smul_eq_mul,mul_one]

def changes (B : Mat k) :=
  ∑ u : Vec k, ∑ v : Form k, hit (v u) * hit (tr (B * dyad u v))

theorem scalar_total_div {ι : Type} [Fintype ι] (g : ι → ℝ) (c : ℝ) :
    (∑ i, g i) / c = ∑ i, g i / c := by simp only [div_eq_mul_inv,sum_mul]

theorem sum_hits (u : Vec k) :
    ∑ v : Form k, hit (v u) = (size k - (if u = 0 then size k else 0))/2 := by
  simp_rw [hit_sign]
  rw [← scalar_total_div,sum_sub_distrib,sum_sign,sum_const,card_univ,form_card,nsmul_eq_mul]
  simp [size]

theorem sum_weight (k : ℕ) :
    ∑ u : Vec k, ∑ v : Form k, hit (v u) = weight k := by
  simp_rw [sum_hits]
  rw [← scalar_total_div,sum_sub_distrib,sum_const,card_univ,vec_card,nsmul_eq_mul]
  simp [weight,size]
  ring

theorem sum_to_zero (B : Mat k) :
    (∑ u, if B u = 0 then size k else 0) = nullSize B * size k := by
  simp only [nullSize,sum_mul,ite_mul,one_mul,zero_mul]

theorem count_changes (B : Mat k) :
    changes B = size k / 4 * (size k - 1 - nullSize B + nullSize (1+B)) := by
  have per (u : Vec k) :
      (∑ v : Form k, hit (v u) * hit (tr (B * dyad u v))) =
        (size k - (if u = 0 then size k else 0) -
          (if B u = 0 then size k else 0) +
          (if (1+B : Mat k) u = 0 then size k else 0))/4 := by
    simp_rw [test,hit_product,← map_add]
    rw [← scalar_total_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sign,sum_sign,
        sum_sign,sum_const,card_univ,form_card,nsmul_eq_mul,LinearMap.add_apply,one_apply_eq_self]
    simp [size]
  unfold changes
  simp_rw [per]
  rw [← scalar_total_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,
    vec_card,nsmul_eq_mul,sum_to_zero B,sum_to_zero (1+B)]
  simp [size]
  ring

theorem odd_changes {B : Mat k} (h : tr B = 1) : threshold k ≤ changes B := by
  rw [count_changes,threshold]
  nlinarith [mul_le_mul_of_nonneg_left (odd_null h) (size_pos k).le]

theorem unit_changes {B : Mat k} (h : rank B = 1) :
    changes B = size k/4 * (size k/2 + hit (tr B)) := by
  have hr := rank_null B
  rw [h,pow_one] at hr
  rw [count_changes,fixed_one h]
  congr 1
  linarith

theorem changes_le {B : Mat k} (h : rank B = 1) : changes B ≤ threshold k := by
  rw [unit_changes h,threshold]
  rcases bit_cases (tr B) with ht|ht <;> rw [ht] <;> simp only [hit_zero,hit_one] <;>
    nlinarith [size_pos k]

theorem changes_id (k : ℕ) : changes (1 : Mat k) = weight k := by
  rw [count_changes,char_two,null_zero,null_id,weight]
  ring

end LocalHilbert
