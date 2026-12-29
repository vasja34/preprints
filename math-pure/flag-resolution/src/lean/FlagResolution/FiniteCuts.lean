module

public import FlagResolution.Vertices
public import FlagResolution.Ramp

/-! # Encoding positive, reflected and central cuts by affine coordinates -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set

def cuts (S : Finset ℝ) : Set ℝ := {a | a = 0 ∨ |a| ∈ S}

theorem cuts_finite (S : Finset ℝ) : (cuts S).Finite := by
  apply (((S.finite_toSet).union (S.finite_toSet.image (fun x => -x))).insert 0).subset
  rintro a (rfl|h)
  · exact Or.inl rfl
  rcases le_total 0 a with k|k
  · rw [abs_of_nonneg k] at h
    exact Or.inr (Or.inl h)
  rw [abs_of_nonpos k] at h
  exact Or.inr (Or.inr ⟨-a,h,neg_neg _⟩)

def symbol (S : Finset ℝ) (a : ℝ) : Letter S :=
  if h : |a| ∈ S then
    if 0 < a then .single ⟨|a|,h⟩ else .reflected ⟨|a|,h⟩
  else .middle

variable {S : Finset ℝ}

def fraction (x : Vec S) (a : ℝ) := (symbol S a).atV x/2
def target (S : Finset ℝ) (r : ℝ) : Vec S := fun a => 2 * ramp r a

variable (pos : ∀ a ∈ S, (0:ℝ) < a) {r : ℝ} (hr : 0 < r)
include pos

theorem fraction_zero (x : Vec S) : fraction x 0 = 1/2 := by
  have h : (0:ℝ) ∉ S := fun k => (pos 0 k).false
  simp [fraction,symbol,h,Letter.atV]

theorem fraction_pos (x : Vec S) (j : S) : fraction x j = x j/2 := by
  obtain ⟨a,h⟩ := j
  simp [fraction,symbol,abs_of_pos (pos a h),h,pos a h,Letter.atV]

theorem fraction_neg (x : Vec S) (j : S) : fraction x (-j.val) = 1-x j/2 := by
  obtain ⟨a,h⟩ := j
  have d := pos a h
  simp [fraction,symbol,abs_of_pos d,h,not_lt.mpr (neg_nonpos.mpr d.le),Letter.atV]
  ring

include hr

theorem target_box : target S r ∈ Icc (0:Vec S) 1 := by
  refine ⟨fun i => mul_nonneg (by norm_num) (ramp_bounds _ _).1,?_⟩
  intro i
  change 2 * ramp r i ≤ 1
  linarith [ramp_anti hr (pos _ i.property).le,ramp_half hr]

theorem target_value {a : ℝ} (e : a ∈ cuts S) : fraction (target S r) a = ramp r a := by
  rcases e with rfl | h
  · rw [fraction_zero pos,ramp_half hr]
  rcases le_total 0 a with k|k
  · rw [abs_of_nonneg k] at h
    rw [fraction_pos pos _ ⟨a,h⟩,target]
    ring
  rw [abs_of_nonpos k] at h
  have u := fraction_neg pos (target S r) ⟨-a,h⟩
  simp only [neg_neg,target,ramp_symm hr] at u
  linarith

omit pos in
theorem respects {x : Vec S} (m : x ∈ chamber (target S r)) {i j : S} (h : i ≤ j) :
    x j ≤ x i := by
  have e := (m (.single j,.reflected i,.whole)).2
  simp only [level,Letter.atV,target] at e
  linarith [e (by linarith [ramp_anti hr (show i.val ≤ j.val from h)])]

end FlagResolution.Cells
