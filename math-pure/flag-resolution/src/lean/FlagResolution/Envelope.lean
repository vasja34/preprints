module

public import FlagResolution.Hinge

/-! # A quadratic upper envelope in the two nontrivial integer cases -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase.Bit
open MeasureTheory Set Scores

variable {m : ℕ} (a b c : Bit m)

theorem high :
    hinge (-2) a b c = (law m).real (a.event ∩ b.event ∩ c.event) := by
  classical
  rw [hinge,← integral_indicator_one ((a.meas.inter b.meas).inter c.meas)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases x : u ∈ a.event <;> by_cases y : u ∈ b.event <;> by_cases z : u ∈ c.event <;>
    norm_num [sum,val,Set.indicator_apply,x,y,z]

theorem low :
    hinge (-1) a b c = average (-1) a b c +
      (law m).real (a.eventᶜ ∩ b.eventᶜ ∩ c.eventᶜ) := by
  classical
  have e := (a.meas.compl.inter b.meas.compl).inter c.meas.compl
  rw [hinge,← integral_sum,← integral_indicator_one e,
    ← integral_add (sum_int _ _ _ _) (show Integrable ((a.eventᶜ ∩ b.eventᶜ ∩ c.eventᶜ).indicator
      (1 : Space m → ℝ)) (law m) from (integrable_const _).indicator e)]
  apply integral_congr_ae
  filter_upwards with u
  by_cases x : u ∈ a.event <;> by_cases y : u ∈ b.event <;> by_cases z : u ∈ c.event <;>
    norm_num [sum,val,Set.indicator_apply,x,y,z]

theorem at_two (e : ¬ (a.key = b.key ∧ b.key = c.key)) :
    hinge (-2) a b c - max (average (-2) a b c) 0 ≤ tent (average (-2) a b c) := by
  have k := avg_bounds (-2) a b c
  norm_num at k
  rw [high]
  apply hinge_algebra (by linarith) (by linarith)
  have h := all_or_none true e
  simp only [result,ite_true,a.mean,b.mean,c.mean] at h
  unfold average
  push_cast
  linarith

theorem at_one (e : ¬ (a.key = b.key ∧ b.key = c.key)) :
    hinge (-1) a b c - max (average (-1) a b c) 0 ≤ tent (average (-1) a b c) := by
  have k := avg_bounds (-1) a b c
  norm_num at k
  have h := all_or_none false e
  simp only [result,Bool.false_eq_true,ite_false,probReal_compl_eq_one_sub a.meas,
    probReal_compl_eq_one_sub b.meas,probReal_compl_eq_one_sub c.meas,
    a.mean,b.mean,c.mean] at h
  let y := average (-1) a b c
  have u : (1-chance a.a a.x + (1-chance b.a b.x) + (1-chance c.a c.x)) = 2 + -y := by
    unfold y average
    push_cast
    ring
  rw [u] at h
  have l := hinge_algebra (show -2 ≤ -y by unfold y; linarith)
    (show -y ≤ 2 by unfold y; linarith) h
  rw [tent_symm] at l
  rw [low]
  change y + _ - max y 0 ≤ tent y
  simp only [max_def] at l ⊢
  split_ifs at l ⊢ <;> linarith

def offset (a b c : Bit m) : ℤ :=
  base a.a a.j + base b.a b.j + base c.a c.j - m

theorem same {u v : Bit m} (e : u.key = v.key) : base u.a u.j = base v.a v.j := by
  simp only [key,Prod.mk.injEq,decide_eq_decide] at e
  simp only [base,e.1,e.2]

theorem envelope (div : 3 ∣ m) :
    hinge (offset a b c) a b c - max (average (offset a b c) a b c) 0 ≤
      tent (average (offset a b c) a b c) := by
  let z := offset a b c
  by_cases l : 0 ≤ z
  · rw [no_left _ _ _ _ l,sub_self]
    exact tent_nn _
  by_cases r : z ≤ -3
  · rw [no_right _ _ _ _ r,sub_self]
    exact tent_nn _
  have d : ¬(a.key=b.key ∧ b.key=c.key) := by
    rintro ⟨p,q⟩
    have e : z = base c.a c.j + base c.a c.j + base c.a c.j - m := by
      rw [show z = offset a b c from rfl,offset,same p,same q]
    obtain ⟨k,hk⟩ := div
    omega
  rcases (show offset a b c = -2 ∨ offset a b c = -1 by change z = -2 ∨ z = -1; omega) with t | t
  · rw [t]
    exact at_two _ _ _ d
  · rw [t]
    exact at_one _ _ _ d

end FlagResolution.Phase.Bit
