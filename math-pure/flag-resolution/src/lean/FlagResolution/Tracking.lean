module

public import FlagResolution.Aligned

/-! # Uniform approximation of the conditional envelope by the same thresholds -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Scores

variable {m : ℕ} {r : ℝ}

theorem fixed_sum (m : ℕ) (s : ℝ) :
    -(singleCut m s + doubleCut m s + doubleCut m s) = s := by
  unfold singleCut doubleCut
  ring

theorem fixed_lower (h : 6 ≤ m) (s : ℝ) (hr : 0 < r)
    (w : |shift m s r| < 2) :
    let y := shift m s r
    tent y - 2*(1/2+splitPart m*y-(2+y)/4)^2 ≤
      2*(m:ℝ)*error m r (singleCut m s) (doubleCut m s) (doubleCut m s) := by
  dsimp only
  obtain ⟨pl,pu,wz,k,v,_⟩ := align h w
  have hm : 0 < m := by omega
  have x : -(m:ℝ)*singleCut m s/r = (1-2*splitPart m)*(m+shift m s r) := by
    unfold singleCut shift
    field_simp
    ring
  have y : -(m:ℝ)*doubleCut m s/r = index m + (1/2+splitPart m*shift m s r) := by
    unfold doubleCut shift splitPart
    field_simp
    ring
  obtain ⟨_,a,f⟩ := located hr hm x ((by positivity : (0:ℝ) ≤ index m + 1).trans k) v
  obtain ⟨b0,b,g⟩ := located hr hm y (by positivity) wz
  exact two_equal hr hm a b b0 (k.trans_eq f.symm) g pl pu (by rw [fixed_sum]) w.le

theorem tracks (h : 6 ≤ m) (d : 3 ∣ m) (s : ℝ) (hr : 0 < r) :
    tent (shift m s r) - 9/(2*(m:ℝ)^2) ≤
      2*(m:ℝ)*error m r (singleCut m s) (doubleCut m s) (doubleCut m s) := by
  rcases lt_or_ge |shift m s r| 2 with w|w
  · exact (sub_le_sub_left (align h w).2.2.2.2.2 _).trans (fixed_lower h s hr w)
  · rw [tent,max_eq_right (sub_nonpos.mpr w)]
    have a := (conditional hr (show 0 < m by omega) d (singleCut m s) (doubleCut m s) (doubleCut m s)).1
    norm_num
    exact le_trans (neg_nonpos.mpr (by positivity)) (mul_nonneg (by positivity) a)

theorem coincidence (l : ℕ) (s : ℝ) (hr : 0 < r) :
    let n := 12*l+6
    2*(n:ℝ)*error n r (-s/2) (-s/4) (-s/4) = tent (shift n s r) := by
  let n := 12*l+6
  have h : 6 ≤ n := by unfold n; omega
  have d : 3 ∣ n := by unfold n; omega
  have t : splitPart n = 1/4 := by
    unfold splitPart
    rw [show index n = 3*l+1 by unfold index n;omega]
    unfold n
    push_cast
    field_simp
    ring
  have a : singleCut n s = -s/2 := by rw [singleCut,t]; ring
  have b : doubleCut n s = -s/4 := by rw [doubleCut,t]; ring
  change 2*(n:ℝ)*error n r _ _ _ = _
  rw [← a,← b]
  have x := conditional hr (show 0 < n by omega) d (singleCut n s) (doubleCut n s) (doubleCut n s)
  rw [fixed_sum] at x
  apply le_antisymm x.2
  rcases lt_or_ge |shift n s r| 2 with w|w
  · have z := fixed_lower h s hr w
    dsimp only at z
    rw [t] at z
    linarith
  · rw [tent,max_eq_right (sub_nonpos.mpr w)]
    norm_num
    exact mul_nonneg (by positivity) x.1

end FlagResolution.Phase
