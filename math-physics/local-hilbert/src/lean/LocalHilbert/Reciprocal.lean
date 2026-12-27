module

public import LocalHilbert.Bundles

/-! The equality construction has a separate, explicit reciprocal hypothesis. -/
@[expose] public section
noncomputable section
namespace LocalHilbert
open Finset Module
open scoped Classical
variable {k : ℕ} {R : Type} [AddCommGroup R] [Fintype R]
variable {T : R →+ Mat k}
variable {S : R →+ Mat k}

def Reciprocal (T S : R →+ Mat k) :=
  ∀ a, a ≠ 0 → ∃ b, b ≠ 0 ∧ S b * T a = 1

theorem unit_total (hS : Free S) {X : Mat k} (hx : rank X = 1) :
    ∑ b, changes (S b * X) ≤ budget R k := by
  have he (b : R) :
      changes (S b * X) = size k/4 * (nz b * (size k/2) + hit (tr (S b * X))) := by
    by_cases hb : b=0
    · simp [hb,changes_zero,tr,nz]
    rw [unit_changes ((free_left hS hb X).trans hx),nz,ite_eq_right hb,one_mul]
  have hf := halves (fun b => tr (S b * X)) (by
    intro a b
    rw [map_add,add_mul,tr,map_add]
    rfl)
  simp_rw [he]
  rw [←mul_sum,sum_add_distrib,←sum_mul,nz_sum,budget]
  rcases hf with h|h <;> rw [h]
  · nlinarith [mul_pos (size_pos k) (width_pos R)]
  · exact le_of_eq (by ring)

theorem null_of_full {X : Mat k} (h : rank X = k) : nullSize X = 1 := by
  have he := rank_null X
  rw [h] at he
  exact mul_left_cancel₀ (size_pos k).ne' (he.trans (mul_one _).symm)

theorem full_total (hk : 0 < k) (hT : Free T) (hS : Free S) (hr : Reciprocal T S)
    {a : R} (ha : a ≠ 0) :
    ∑ b, changes (S b * T a) = width R/2 * weight k := by
  obtain ⟨c,hc,hs⟩ := hr a ha
  have he (b : R) : changes (S b * T a) =
      nz b * (weight k/2) + (if b=c then weight k/2 else 0) := by
    by_cases hb : b=0
    · simp [hb,hc.symm,changes_zero,nz]
    rw [nz,ite_eq_right hb,one_mul]
    by_cases he : b=c
    · rw [he,hs,changes_id,ite_eq_left rfl]
      ring
    have hn : c+b ≠ 0 := fun h => he (by
      have hcb : S c = S b := by
        have hz : S c + S b = 0 := by rw [← map_add,h,map_zero]
        exact (eq_neg_of_add_eq_zero_left hz).trans (neg_vec _)
      exact (free_inj hk hS hcb).symm)
    have hh (d : R) (hd : d ≠ 0) : nullSize (S d * T a) = 1 :=
      null_of_full ((free_left hS hd (T a)).trans (free_one hT ha))
    have hu := hh (c+b) hn
    rw [map_add,add_mul,hs] at hu
    rw [ite_eq_right he,add_zero,count_changes,hu,hh b hb,weight]
    ring
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,nz_sum]
  simp only [sum_ite_eq',mem_univ,ite_true]
  ring
variable [Nontrivial R]

abbrev Panel (R : Type) [Fintype R] (k : ℕ) := PiLp 2 (fun _ : R => Screen k)

def exhibit (S : R →+ Mat k) (B : Mat k) : Panel R k :=
  Real.sqrt (threshold k / budget R k) •
    (WithLp.toLp 2 (fun a => model (S a * B)) : Panel R k)

theorem exhibit_sq (S : R →+ Mat k) (B X : Mat k) :
    dist (exhibit S (B+X)) (exhibit S B)^2 = (∑ a, changes (S a * X)) / budget R k := by
  have hn := threshold_pos k
  have ht := budget_pos R k
  rw [exhibit,exhibit,dist_smul₀,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),
    PiLp.dist_sq_eq_of_L2]
  simp only [mul_add,model_sq,←Finset.sum_div]
  field_simp

theorem family_sharp (hk : 0 < k) (hT : Free T) (hS : Free S) (hr : Reciprocal T S) :
    ∃ f : Mat k → Panel R k, Short f 1 ∧
      ∀ a, a ≠ 0 → ∀ B, dist (f (B+T a)) (f B)^2 = factor R k := by
  refine ⟨exhibit S,?_,fun a ha B => ?_⟩
  · intro B X hx
    rw [exhibit_sq,div_le_iff₀ (budget_pos R k),one_mul]
    exact unit_total hS hx
  rw [exhibit_sq,full_total hk hT hS hr ha,div_eq_iff (budget_pos R k).ne',
    mul_comm (factor R k),factor_key]

end LocalHilbert
