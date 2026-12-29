import Splitting.Separation

namespace Splitting
open Term

/-- This indicator is used for existence. It is not an algorithm for subgroup membership. -/
noncomputable def indicator (s : Term → Prop) (u x : Term) : Bool :=
  @decide (Inside s u x) (Classical.propDecidable _)

theorem indicator_iff (s : Term → Prop) (u x : Term) :
    indicator s u x = true ↔ Inside s u x := by
  classical
  exact decide_eq_true_iff

theorem settings_iff {s : Term → Prop} {u : Term} (hu : s u) : Tells s ↔ Span s u a :=
  selection (indicator_iff s u) hu

end Splitting
