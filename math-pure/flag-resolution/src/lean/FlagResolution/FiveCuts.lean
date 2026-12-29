module

public import FlagResolution.TwoTails

/-! # A dimension-six test using only five thresholds -/

@[expose] public section
noncomputable section
namespace FlagResolution.Reader
open Chains

def pairSteps : Steps := {(1,2),(1,1)}
def five : Set ℝ := {-2,-1,0,1,2}
def data : Set Query := insert (.C 2)
  (baseTests ∪ (stepTests 0 2 1 ∪ stepTests 1 2 2))

theorem three_plan : Plan pairSteps 3 := by
  have y : Reach pairSteps 2 :=
    .add (p := 1) (q := 1) (by simp [pairSteps]) .one .one
  refine ⟨.add (p := 1) (q := 2) (by simp [pairSteps]) .one y,?_⟩
  simp [pairSteps]

theorem pulls : tests 1 3 pairSteps = data := by
  ext q
  simp [tests,pairSteps,data,step,level,stepTests]
  norm_num

theorem endpoints {i : Query} (e : i ∈ data) : i.onSet five := by
  simp only [data,baseTests,stepTests,Set.mem_insert_iff,Set.mem_singleton_iff,
    Set.mem_union] at e
  rcases e with rfl | (rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals simp [Query.onSet,five]

theorem reading {P : Law} {δ : ℝ} (e : Close P.mean (flat Q) δ data) :
    6*(Q 2-2*Q 3-18*δ) ≤ P.tail 6 := by
  rw [← pulls] at e
  have a := robust (by norm_num : (0:ℝ) < 1) gaussian_half three_plan e
  norm_num [pairSteps] at a
  exact a

theorem error_allowed {P : Law} (e : Close P.mean (flat Q) (1/1000) data) :
    1/100 < P.tail 6 := by linarith [reading e,two,three]

theorem exact {P : Law} (e : P.matchesOn (flat Q) five) : 0.1194 < P.tail 6 := by
  have c : Close P.mean (flat Q) 0 data := fun i hi =>
    by rw [e i (endpoints hi),sub_self,abs_zero]
  linarith [reading c,two,three]

theorem three_cuts : IsLeast (Window.caps 1) 4 := by
  have u := Window.decreases (Window.positive_left.trans Window.separation)
    Window.rise_neg.le (by norm_num [Window.right] : Window.right < 1)
  simpa [(u.trans Window.rise_neg).not_gt] using
    Window.exact_cap (by norm_num : (0:ℝ) < 1)

end FlagResolution.Reader
