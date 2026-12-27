import NoisyTomography.Bisect

/-! Decisions by hand and a family attaining quadratic amplification. -/
noncomputable section
open Matrix Real SymplecticTomography SymplecticTomography.Certificate Set Filter Topology
namespace NoisyTomography

namespace Bench
variable {a b l t : ℝ} {y : Three}

theorem diagonal_iff (ha : 0 < a) (hb : 0 < b) (hl : 1 ≤ l) :
    Fits list l y (two a b) ↔
    y 2 = a+b ∧ b+l*(a-y 0) = a⁻¹ ∧ a+l*(b-y 1) = b⁻¹ := by
  constructor
  · intro hx
    have e := force_stationary hx
    rw [gradient,two_inv ha hb] at e
    have z := congrArg (fun D : Form OneMode => D rowX rowY) e
    have x := congrArg (fun D : Form OneMode => D rowX rowX) e
    have v := congrArg (fun D : Form OneMode => D rowY rowY) e
    simp [rowX,rowY,two] at x v z
    have r : a + b - y 2 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (by linarith : l ≠ 0)
      simpa [mul_eq_zero] using z
    rw [r,mul_zero,add_zero] at x v
    exact ⟨by linarith,x,v⟩
  · rintro ⟨e,x,v⟩
    apply stationary_fits (flat_raw.admissible hl)
    refine ⟨two_pos ha hb,fun D _ => ?_⟩
    rw [← force_test,gradient,two_inv ha hb]
    congr 2
    ext i j
    rcases i with (i|i) <;> rcases j with (j|j) <;> fin_cases i <;> fin_cases j <;>
      simp [e,x,v,two]

theorem shortcut (ha : 0 < a) (hb : 0 < b) :
    Fits list 1 y (two a b) ↔ y 2 = a+b ∧ y 2-y 0 = a⁻¹ ∧ y 2-y 1 = b⁻¹ := by
  rw [diagonal_iff ha hb le_rfl]
  constructor <;> rintro ⟨e,p,q⟩ <;> exact ⟨e,by linarith,by linarith⟩

theorem direct :
    Fits list 1 ![5/2,2,3] (two 2 1) ∧ Fits list 1 ![2,5/2,3] (two 1 2) ∧
    Fits list 1 ![1,1,2] (two 1 1) := by
  norm_num [shortcut]

theorem refused : ¬ ∃ a b, Fits list 1 ![5/2,2,4] (two a b) := by
  rintro ⟨a,b,h⟩
  have p : 0 < a := by simpa [two,rowX] using h.1.diag_pos (i := rowX)
  have q : 0 < b := by simpa [two,rowY] using h.1.diag_pos (i := rowY)
  obtain ⟨r,x,y⟩ := (shortcut p q).mp h
  norm_num at r x y
  have k := congrArg Inv.inv x
  have d := congrArg Inv.inv y
  norm_num at k d
  linarith

def leftData (t : ℝ) : Three := ![3*t-(2*t)⁻¹,3*t-t⁻¹,3*t]
def rightData (t : ℝ) : Three := ![3*t-t⁻¹,3*t-(2*t)⁻¹,3*t]

theorem exchange (h : 0 < t) :
    Fits list 1 (leftData t) (two (2*t) t) ∧ Fits list 1 (rightData t) (two t (2*t)) ∧
    values list (two (2*t) t) - values list (two t (2*t)) =
      (2*t^2) • (leftData t - rightData t) := by
  rw [shortcut (by positivity) h,shortcut h (by positivity),two_read,two_read]
  simp [leftData,rightData]
  refine ⟨by ring,by ring,?_,?_,by ring⟩ <;> field_simp

end Bench
end NoisyTomography
