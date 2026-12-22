module

public import Mathlib

@[expose] public section

noncomputable section
namespace RankComparison
open Set

def both (x : ℝ × ℝ) : ℝ × ℝ := (x.1^2, x.2^2)
def either (x : ℝ × ℝ) : ℝ × ℝ := (2*x.1 - x.1^2, 2*x.2 - x.2^2)
def gap (x : ℝ × ℝ) : ℝ := x.2 - x.1

-- At a positive maximum of the gap, both independent Boolean operations
-- must leave the gap unchanged. This is possible only at (0,1).
theorem amplify {S : Set (ℝ × ℝ)} (bound : S ⊆ Icc (0,0) (1,1))
    (sq : MapsTo both S S) (un : MapsTo either S S)
    {a b : ℝ} (mem : (a,b) ∈ S) (e : a < b) :
    (0,1) ∈ closure S := by
  have hs : closure S ⊆ Icc (0,0) (1,1) := closure_minimal bound isClosed_Icc
  have hcompact : IsCompact (closure S) := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have sq' := sq.closure (by unfold both; fun_prop)
  have un' := un.closure (by unfold either; fun_prop)
  obtain ⟨x,hx,hm⟩ := hcompact.exists_isMaxOn
    (show (closure S).Nonempty from ⟨_,subset_closure mem⟩)
    (show Continuous gap by unfold gap; fun_prop).continuousOn
  have extremal (y : ℝ × ℝ) (hy : y ∈ closure S) (h : gap y = gap x) :
      y.1 + y.2 = 1 ∧ gap (both y) = gap x := by
    have pos : 0 < gap y := h.symm ▸ lt_of_lt_of_le (sub_pos.mpr e) (hm (subset_closure mem))
    have u : gap (both y) ≤ gap x := hm (sq' hy)
    have v : gap (either y) ≤ gap x := hm (un' hy)
    rw [← h] at u v
    have q : gap (both y) = gap y := by
      unfold both either gap at *
      dsimp only at *
      linarith
    refine ⟨?_,q.trans h⟩
    apply mul_left_cancel₀ pos.ne'
    unfold gap both at *
    dsimp only at *
    linarith
  obtain ⟨s,t⟩ := extremal x hx rfl
  have w := (extremal (both x) (sq' hx) t).1
  have z := hm (subset_closure mem)
  change b - a ≤ x.2 - x.1 at z
  change x.1^2 + x.2^2 = 1 at w
  have h : x.1 * x.2 = 0 := by nlinarith [congrArg (fun a : ℝ => a^2) s]
  have hy : 0 < x.2 := by linarith
  have hx0 := (mul_eq_zero.mp h).resolve_right hy.ne'
  have eq : x = (0,1) := Prod.ext hx0 (show x.2 = 1 by linarith)
  exact eq ▸ hx

theorem near {S : Set (ℝ × ℝ)} (h : (0,1) ∈ closure S) {ε : ℝ} (he : 0 < ε) :
    ∃ u ∈ S, u.1 < ε ∧ 1 - ε < u.2 := by
  obtain ⟨x,hx,d⟩ := Metric.mem_closure_iff.mp h ε he
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at d
  exact ⟨x,hx,by linarith [(abs_lt.mp d.1).1],by linarith [(abs_lt.mp d.2).2]⟩

end RankComparison
