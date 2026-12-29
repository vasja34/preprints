module

public import FlagResolution.Sampler

/-! # Selecting a measurable finite resolution outside the bad radii -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open MeasureTheory Set

def resolution (j : ℕ) := 3*(j+1)
theorem resolution_pos (j : ℕ) : 0 < resolution j := by unfold resolution; omega

def safe (S : Set ℝ) (r : ℝ) (j : ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r ≤ |a| ∨ r ≤ |b| ∨ r ≤ |c| ∨
    2*r ≤ (resolution j:ℝ)*|-(a+b+c)-r|

theorem safe_closed (S : Set ℝ) (j : ℕ) : IsClosed {r | safe S r j} := by
  let u (a b c : ℝ) := {r | r ≤ |a| ∨ r ≤ |b| ∨ r ≤ |c| ∨
    2*r ≤ (resolution j:ℝ)*|-(a+b+c)-r|}
  have v (a b c : ℝ) : IsClosed (u a b c) :=
    isClosed_Iic.union (isClosed_Iic.union (isClosed_Iic.union
      (isClosed_le (f := fun r : ℝ => 2*r) (g := fun r : ℝ => (resolution j:ℝ)*|-(a+b+c)-r|)
        (by fun_prop) (by fun_prop))))
  have e : {r | safe S r j} = ⋂ a ∈ S, ⋂ b ∈ S, ⋂ c ∈ S, u a b c := by
    ext r
    simp [safe,u]
  rw [e]
  exact isClosed_biInter fun _ _ => isClosed_biInter fun _ _ =>
    isClosed_biInter fun _ _ => v _ _ _

def usable (S : Set ℝ) (r : ℝ) (j : ℕ) := safe S r j ∨ ¬ ∃ k, safe S r k

theorem has_choice (S : Set ℝ) (r : ℝ) : ∃ j, usable S r j := by
  by_cases h : ∃ j, safe S r j
  · exact ⟨h.choose,Or.inl h.choose_spec⟩
  exact ⟨0,Or.inr h⟩

open scoped Classical in
def select (S : Set ℝ) (r : ℝ) := Nat.find (has_choice S r)

theorem measurable_select (S : Set ℝ) : Measurable (select S) := by
  classical
  have e : {r | ∃ j, safe S r j} = ⋃ j, {r | safe S r j} := by ext; simp
  have h := MeasurableSet.iUnion fun j => (safe_closed S j).measurableSet
  rw [← e] at h
  exact measurable_find (has_choice S) fun k => (safe_closed S k).measurableSet.union h.compl

theorem select_safe {S : Set ℝ} {r : ℝ} (e : ∃ j, safe S r j) : safe S r (select S r) := by
  classical
  exact (Nat.find_spec (has_choice S r)).resolve_right (not_not.mpr e)

theorem safe_response {S : Set ℝ} {r : ℝ} {j : ℕ} (hr : 0 < r) (e : safe S r j)
    {i : Query} (hi : i.onSet S) : response (resolution j) r i = clipped (ramp r) i := by
  have m := resolution_pos j
  by_cases u : shorter i
  · rw [short hr m i (by cases i <;> exact u),ramp_table hr]
  cases i with
  | T a b c =>
    rw [← sub_eq_zero]
    change error (resolution j) r a b c = 0
    rcases e _ hi.1 _ hi.2.1 _ hi.2.2 with x|y|z|t
    · exact outside hr m x _ _
    · exact (swap _ _ _ _ _).trans (outside hr m y _ _)
    · exact (cycle _ _ _ _ _).trans (outside hr m z _ _)
    have g : 2 ≤ |shift (resolution j) (-(a+b+c)) r| := by
      unfold shift
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),show -(a+b+c)/r-1 = (-(a+b+c)-r)/r by rw [sub_div,div_self hr.ne'],
        abs_div,abs_of_pos hr,← mul_div_assoc,le_div_iff₀ hr]
      exact t
    obtain ⟨l,b⟩ := conditional hr m (dvd_mul_right 3 _) a b c
    rw [off g] at b
    exact le_antisymm (nonpos_of_mul_nonpos_right b (by positivity)) l
  | _ => exact (u trivial).elim

end FlagResolution.Phase
