module

public import FlagResolution.TestPair

/-! # The exact conditional envelope at every signed distance -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Scores

variable {m : ℕ} {x a r y : ℝ}

theorem located (hr : 0 < r) (hm : 0 < m) (eq : -(m:ℝ)*a/r = x)
    (l : 0 ≤ x) (u : x < m) : a ≤ 0 ∧ |a| < r ∧ distance m r a = x := by
  have v : (0:ℝ) < m := by positivity
  have t := (div_lt_iff₀ hr).mp (eq.trans_lt u)
  have d : a ≤ 0 := by
    by_contra! n
    have k := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos v) n) hr
    linarith
  rw [distance,abs_of_nonpos d]
  exact ⟨d,lt_of_mul_lt_mul_left (by linarith : (m:ℝ)* -a < m*r) v.le,by rwa [mul_neg,← neg_mul]⟩

theorem envelope_exact (hr : 0 < r) (hm : 0 < m) (d : 3 ∣ m) (w : |y| < 2) :
    ∃ a b, shift m (-(a+b+b)) r = y ∧ 2*(m:ℝ)*error m r a b b = tent y := by
  let x := (m:ℝ)-1+y/2
  let p := (2+y)/4
  let a := -(r*x)/m
  let b := -(r*p)/m
  have m3 : (3:ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  obtain ⟨yl,yu⟩ := abs_lt.mp w
  have i : 1 ≤ x := by unfold x; linarith
  have pl : 0 ≤ p := by unfold p; linarith
  have pu : p < 1 := by unfold p; linarith
  have e : shift m (-(a+b+b)) r = y := by
    unfold shift a b p x
    field_simp
    ring
  have atx : -(m:ℝ)*a/r = x := by unfold a; field_simp
  have atp : -(m:ℝ)*b/r = p := by unfold b; field_simp
  obtain ⟨_,au,ax⟩ := located hr hm atx (by linarith) (by unfold x; linarith)
  obtain ⟨bl,bu,bp⟩ := located hr hm atp pl (by linarith)
  refine ⟨a,b,e,le_antisymm ?_ ?_⟩
  · rw [← e]; exact (conditional hr hm d a b b).2
  · have t := two_equal (j := 0) hr hm au bu bl (by simpa [ax] using i) (by simpa using bp)
      pl pu e w.le
    simpa [p] using t

end FlagResolution.Phase
