module

public import FlagResolution.SignTable

/-! # Regular rows from polynomial flags and the Gaussian target -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window

theorem gaussian_panel {h : ℝ} (hh : 0 < h) : Displays h (flat Q) (ideal h) := by
  have a (i : Sign) : Q (pt h i) = axis (m₀ h) i := by
    cases i <;> simp only [pt,axis,gaussian_neg,gaussian_half,m₀] <;> ring
  have b (i j : Sign) : pair Q (pt h i) (pt h j) = both (m₀ h) i j := by
    cases i <;> cases j <;> simp [pair,pt,both,hh,hh.not_gt,
      gaussian_neg,gaussian_half,m₀,show -h+-h < 0 by linarith,show ¬ h+h < 0 by linarith] <;> ring
  refine ⟨a,a,a,b,b,b,?_⟩
  intro i j k
  cases i <;> cases j <;> cases k <;>
    simp [flat,pt,ideal,Data.three,inside,hh,hh.not_gt,show -h+-h < 0 by linarith,
      show ¬ h+h < 0 by linarith,gaussian_neg,gaussian_half,m₀,m₁,m₂] <;> ring_nf

theorem regular_pair {u : ℝ} (p : 0 ≤ u) (i j : Sign) :
    max (axis u i+axis u j-1) 0 = both u i j := by
  cases i <;> cases j <;> simp only [axis,both,max_def] <;> split <;> linarith

theorem regular_triple {u : ℝ} (p : 0 ≤ u) (t : u ≤ 1/2) (i j k : Sign) :
    max (axis u i+axis u j+axis u k-2) 0 = (regular u).three i j k := by
  cases i <;> cases j <;> cases k <;>
    simp only [axis,regular,Data.three] <;>
    first | congr 1; ring1 | exact max_eq_right (by linarith)

theorem polynomial {h u : ℝ} {f : ℝ → ℝ} (p : 0 ≤ u) (t : u ≤ 1/2)
    (e : ∀ i : Sign, f (pt h i) = axis u i) :
    Displays h (clipped f) (regular u) := by
  refine ⟨e,e,e,?_,?_,?_,?_⟩
  all_goals intros; simp only [clipped,e,regular_pair p,regular_triple p t]
  all_goals rfl

theorem Displays.minimum {h : ℝ} {w : Draw} {u : ℝ}
    (r : Displays h w.read (regular u)) : minimal h w := by
  have a := r.A
  have b := r.B
  have c := r.C
  have t := r.T
  have f (i j k : Sign) (e : (regular u).three i j k = max (2*u-1/2) 0)
      (s : axis u i+axis u j+axis u k-2 = 2*u-1/2) :
      minimumAt w (pt h i) (pt h j) (pt h k) := by
    rw [minimumAt,t,c,a,b,e]
    exact congrArg (fun v => max v 0) s.symm
  exact ⟨f .mid .low .low rfl (by simp [axis]; ring),
    f .low .mid .low rfl (by simp [axis]; ring),f .low .low .mid rfl (by simp [axis]; ring)⟩

end FlagResolution.Window
