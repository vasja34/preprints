module

public import CubicLifts.TestPolynomials
public import CubicLifts.Criterion
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Count the same nonzero slope incidences by abscissa and by slope. -/

@[expose] public section
namespace CubicLifts

open Polynomial Finset
variable {p : ℕ} [Fact p.Prime] {c : ZMod p × ZMod p}

theorem few_zeroes {P : (ZMod p)[X]} {d : ℕ} {f : ZMod p → ZMod p}
    (hd : P.natDegree = d) (h : 0 < d) (he : ∀ x, P.eval x = f x) :
    #{x | f x = 0} ≤ d := by
  have hn : P ≠ 0 := by intro e; simp [e] at hd; omega
  refine (card_le_card (t := P.roots.toFinset) ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq hd))
  intro x hx
  rw [Multiset.mem_toFinset,mem_roots hn,IsRoot,he]
  exact (mem_filter.mp hx).2

theorem four_incidents (h₃ : (3:ZMod p) ≠ 0) (c : ZMod p × ZMod p) (m : ZMod p) :
    #{x | slopeEquation c (-m,1) x = 0} ≤ 4 := by
  let Q : (ZMod p)[X] := C 9*X^4 + (C (6*c.1)*X^2+C (c.1^2)-C (4*m^2)*graphPoly c)
  have h9 : (9:ZMod p) ≠ 0 := by rw [show (9:ZMod p) = 3^2 by ring]; exact pow_ne_zero _ h₃
  have hq : Q.natDegree = 4 := by
    unfold Q
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul h9, natDegree_X_pow]
    rw [natDegree_C_mul h9, natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    have ha := natDegree_C_mul_le (4*m^2) (graphPoly c)
    rw [graph_degree] at ha
    have hb : (C (6*c.1)*X^2+C (c.1^2)).natDegree ≤ 2 := by compute_degree!
    omega
  apply few_zeroes hq (by decide)
  intro x
  simp only [Q,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,graph_eval,graph,slopeEquation]
  ring

def row (c : ZMod p × ZMod p) (x : ZMod p) :=
  univ.filter fun m => m ≠ 0 ∧ slopeEquation c (-m,1) x = 0

def column (c : ZMod p × ZMod p) (m : ZMod p) :=
  univ.filter fun x => m ≠ 0 ∧ slopeEquation c (-m,1) x = 0

def useful (c : ZMod p × ZMod p) :=
  univ.filter fun m => m ≠ 0 ∧ 2 ≤ (abscissae c (-m,1)).card

theorem row_estimate (hp : 5 ≤ p) (c : ZMod p × ZMod p) (x : ZMod p) :
    2 ≤ (row c x).card +
      2*((if graph c x = 0 then 1 else 0) + (if gradient c x = 0 then 1 else 0) +
      (if graph c x ^ (p/2) = -1 then 1 else 0)) := by
  by_cases hz : graph c x = 0
  · rw [ite_eq_left hz]; omega
  by_cases hg : gradient c x = 0
  · rw [ite_eq_left hg]; omega
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hz with hs | hs
  · have h₂ := two_ne (p := p) hp
    obtain ⟨y,hy⟩ := IsSquare.exists_sq _ ((ZMod.euler_criterion p hz).mpr hs)
    have hyn : y ≠ 0 := by rintro rfl; apply hz; rw [hy]; ring
    let m := gradient c x / (2*y)
    have hm := div_ne_zero hg (mul_ne_zero h₂ hyn)
    have he : gradient c x = m * (2*y) := (div_mul_cancel₀ _ (mul_ne_zero h₂ hyn)).symm
    have hm' : m ≠ -m := by
      intro e
      apply mul_ne_zero h₂ hm
      linear_combination e
    have hh : slopeEquation c (-m,1) x = 0 := by
      change 1^2 * gradient c x ^ 2 - 4*(-m)^2*graph c x = 0
      rw [he,hy]
      ring
    have ht : slopeEquation c (-(-m),1) x = 0 := by
      simp only [slopeEquation, neg_sq] at hh ⊢
      exact hh
    have hcard : 1 < (row c x).card := one_lt_card_iff.mpr
      ⟨m,-m,mem_filter.mpr ⟨mem_univ _,hm,hh⟩,
        mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr hm,ht⟩,hm'⟩
    omega
  · rw [ite_eq_left hs]; omega

theorem column_estimate (hp : 5 ≤ p) (c : ZMod p × ZMod p) (m : ZMod p) :
    (column c m).card ≤
      4*(if m ∈ useful c then 1 else 0) + (if octic c m = 0 then 1 else 0) +
      (if octic c m ^ (p/2) = 1 then 1 else 0) := by
  by_cases h : m ∈ useful c
  · have h4 : (column c m).card ≤ 4 :=
      (card_le_card (fun x hx => mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hx).2.2⟩)).trans (four_incidents (three_ne hp) c m)
    rw [ite_eq_left h]; omega
  by_cases he : (column c m).Nonempty
  · obtain ⟨r,hr⟩ := he
    obtain ⟨hm, hq⟩ := (mem_filter.mp hr).2
    have hs : ¬twoMarks c (-m,1) := fun e =>
      h (mem_filter.mpr ⟨mem_univ _,hm,(marks_iff _ _).mp e⟩)
    have ho : (column c m).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have hu : (-m,(1:ZMod p)).1 ≠ 0 := neg_ne_zero.mpr hm
      obtain ⟨z,hz⟩ := slope_point (two_ne hp) hu (mem_filter.mp hx).2.2
      obtain ⟨t,ht⟩ := slope_point (two_ne hp) hu (mem_filter.mp hy).2.2
      exact of_not_not (fun ne => hs ⟨(x,z),(y,t),hz,ht,ne⟩)
    by_cases hz : octic c m = 0
    · rw [ite_eq_left hz]; omega
    have hv := (ZMod.euler_criterion p hz).mp (single_square (two_ne hp) (three_ne hp) hm hq hs)
    rw [ite_eq_left hv]; omega
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty]; omega

theorem incidence_inequality (hp : 5 ≤ p) (hs : smooth c) :
    2*p ≤ 4*(useful c).card + #{m | octic c m ^ (p/2) = 1} +
      2*#{x | graph c x ^ (p/2) = -1} + 18 := by
  have a := sum_le_sum (s := univ) (fun x _ => row_estimate hp c x)
  have b := sum_le_sum (s := univ) (fun m _ => column_estimate hp c m)
  have eq : ∑ x, (row c x).card = ∑ m, (column c m).card := by
    simp only [row,column,card_filter]
    exact sum_comm
  have hz := few_zeroes (graph_degree c) (by decide) (graph_eval c)
  have hg := few_zeroes (gradient_degree (three_ne hp) c) (by decide) (gradient_eval c)
  have ho := few_zeroes (octic_degree hs) (by decide) (octic_eval c)
  simp only [sum_add_distrib, ← Finset.mul_sum, sum_boole, Nat.cast_id, sum_const, card_univ,
    ZMod.card, smul_eq_mul, eq, filter_mem_eq_inter, univ_inter] at a b
  omega

end CubicLifts
