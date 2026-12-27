module

public import History.TwoCuts
public import History.Protocol

@[expose] public section

/-! Actual local windows with a common pair of nested comparison cuts.
The lower bounds persist even for an observer told the entire model
except for the hidden wiring or position. -/
namespace History
noncomputable section
open Row

variable (c : Calibrated)

def fourRun (b u : Bool) : Run (fourMeasure c) (sizeAt c.p u) :=
  finiteRun (V := Four) (ι := State) (stateWeight c.w c.p) (d := fourMeasure c) (by intro s; simp only [fourMeasure,fourRank,integralSum]) (fourCuts c b u)

def fourPair (u : Bool) : Pair (fourMeasure c) (sizeAt c.p u) where
  A := fourRun c true u
  B := fourRun c false u
  chart := fourSplit c u

def fourBase : Baseline (fourMeasure c) := ⟨fourPair c false,firstComparison c⟩

theorem both_cuts :
    let S := fourBase c
    let T : Pair (fourMeasure c) c.p := fourPair c true
    let d := fourMeasure c
    let a := S.B.cuts.u
    triple S.B.cuts = 1/6 ∧ triple T.B.cuts = c.t ∧
    d.d (a x ⊔ a y ⊔ a z) = 5/6 ∧
    ∃ other : Comparison S.B.cuts (2/3) (2/9), S.cmp.H ≤ other.H ∧
      ∀ r, r ≠ ref → d.d (S.cmp.H ⊓ a r) = 5/18 ∧ d.d (other.H ⊓ a r) = 4/9 :=
  ⟨tilted_triple c false,tilted_triple c true,saturated_join c,secondComparison c,
    ordered_auxiliary,fun r hr => ⟨both_intersections c false r hr,both_intersections c true r hr⟩⟩

variable {p e : ℝ} {h n m : ℕ}

def fixedDecision {E : Type} [Lattice E] [OrderTop E] {d : Measure E}
    (S : Baseline d) (T : Pair d p) (e : ℝ) (h : ℕ) : Prop :=
  ∃ decode : (Bool → Address → ℝ) → Bool, ∀ ab reply,
    (∀ moved a, valid h a → |reply moved a - pool S T ab moved h a| ≤ e) →
    decode reply = ab

theorem both_decision (ex : c.t = extremum c.p) (he : 0 ≤ e) (hh : 2 ≤ h) :
    fixedDecision (fourBase c) (fourPair c true) e h ↔ 2*e < 1/24 - residualCap c.p := by
  classical
  let S := fourBase c
  let T : Pair (fourMeasure c) c.p := fourPair c true
  constructor
  · rintro ⟨decode,right⟩
    by_contra! bad
    have over : margin c.p/2 ≤ e := by
      have bound : margin c.p ≤ 2*e := max_le (by linarith) bad
      linarith
    obtain ⟨z,common⟩ := common_table S T (both_cuts c).1 ((both_cuts c).2.1.trans ex) hh
    have eq (b : Bool) := right b z fun r a ha => (common b r a ha).trans over
    exact Bool.false_ne_true ((eq false).symm.trans (eq true))
  · intro gap
    refine ⟨fun z => decide ((h:ℝ)-z true (key h) > cutValue c.p), ?_⟩
    intro ab z ok
    have err := ok true (key h) (key_valid hh)
    exact Bool.eq_iff_iff.mpr ((decide_eq_true_iff).trans
      (scale_decision S T hh ab (z true (key h)) (err.trans_lt (by linarith))).1)

theorem both_search (ex : c.t = extremum c.p) (he : 0 ≤ e) (hh : 2 ≤ h) (hn : 2 ≤ n) :
    fixedSearch (fourBase c) (fourPair c true) e h n m ↔
      n ≤ 2^m ∧ 2*e < 1/24 - residualCap c.p := by
  refine ⟨witness_budget _ _ (both_cuts c).1 ((both_cuts c).2.1.trans ex) he hh hn,?_⟩
  rintro ⟨bound,gap⟩
  obtain ⟨ask,decode,ok,right⟩ := strategy_upper hh (by omega) bound gap
  exact ⟨ask,decode,ok,right _ _⟩

theorem nested_extreme (hp : 0 < p) (half : p ≤ 1/2) :
    ∃ k : Calibrated, k.p = p ∧ k.t = extremum p ∧
      ∀ h, 2 ≤ h →
      pool (fourBase k) (fourPair k true) false true h (key h) -
      pool (fourBase k) (fourPair k true) true true h (key h) = margin p := by
  obtain ⟨w,law⟩ := mass_law hp.le half
  let k : Calibrated := ⟨p,extremum p,w,law,hp.le,half⟩
  exact ⟨k,rfl,rfl,fun _ hh => exact_gap _ _ (both_cuts k).1 (both_cuts k).2.1 hh⟩

end
end History
