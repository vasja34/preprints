module

public import LocalHilbert.Strict
public import LocalHilbert.Subspace

/-! Explicit inverse and minimum statements for the three-direction example. -/
@[expose] public section
noncomputable section
namespace LocalHilbert.Three
open Finset


theorem inverse_gap :
    Ring.inverse X + Ring.inverse Y ≠ Ring.inverse (X+Y) :=
  not_closed (Ring.inverse_mul_cancel _ (invertible_of_full all_full.1))
    (Ring.inverse_mul_cancel _ (invertible_of_full all_full.2.1))
    (Ring.inverse_mul_cancel _ (invertible_of_full all_full.2.2))

theorem strict_min {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Mat 3 → H} (h : Short f 1) :
    ∃ D ∈ ({X,Y,X+Y} : Finset (Mat 3)), ∃ B, dist (f (B+D)) (f B)^2 ≤ 35/18 := by
  by_contra! he
  have hh (D) (hd : D ∈ ({X,Y,X+Y} : Finset (Mat 3))) :
      (Fintype.card (Mat 3):ℝ) * (35/18) < energy f D := by
    have hb := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun B _ => he D hd B)
    simpa only [sum_const,nsmul_eq_mul,card_univ,energy] using hb
  linarith only [strict_mean h,hh X (by simp),hh Y (by simp),hh (X+Y) (by simp)]

end LocalHilbert.Three
