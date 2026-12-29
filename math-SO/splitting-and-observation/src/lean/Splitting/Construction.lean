import Splitting.Coordinates

namespace Splitting
open Term Form Run

def leaves : Term → Nat
  | a | b | c => 1
  | x ◇ y => leaves x + leaves y

def width : Form → Nat
  | mid => 0
  | pos r | neg r => strokes r + 1

theorem bound_up (s : Form) : width (up s) ≤ width s + 1 := by
  cases s with
  | neg r => cases r <;> simp [width,up,strokes] <;> omega
  | _ => simp [width,up,strokes]

theorem bound_down (s : Form) : width (down s) ≤ width s + 1 := by
  cases s with
  | pos r => cases r <;> simp [width,down,strokes] <;> omega
  | _ => simp [width,down,strokes]

theorem read_bound (x : Term) (s : Form) : width (feed x s) ≤ width s + leaves x := by
  induction x generalizing s with
  | a => exact bound_up _
  | b => exact bound_down _
  | c => simp [feed,leaves]
  | join x y hx hy =>
    have i := hx s
    have j := hy (feed x s)
    simp only [feed,leaves]
    omega

theorem finite_bound (x : Term) : width (normal x) ≤ leaves x := by
  simpa only [normal,width,Nat.zero_add] using read_bound x mid

theorem glued (r s : Run) : strokes (stitch r s) = strokes r + strokes s + 1 := by
  induction s <;> simp_all [stitch,strokes] <;> omega

theorem expanded (r s : Run) :
    strokes (copiesOf r s) + 1 = (strokes r + 1) * (strokes s + 1) := by
  induction r with
  | tip => simp [copiesOf,strokes]
  | more r ih =>
    rw [copiesOf,glued,strokes,Nat.add_mul _ 1, Nat.one_mul]
    omega

theorem shape_width (x y : Form) :
    width (traceShape x y) = width x * width y := by
  cases x <;> cases y <;> simp [width,traceShape,expanded]

def build (d x y : Term) : Form :=
  match normal d, normal x, normal y with
  | mid, _, _ | _, mid, _ | _, _, mid => mid
  | p, q, r => traceShape p (traceShape q r)

theorem built (d x y : Term) : build d x y = normal (law d x y) := by
  simp only [law,trace_correct,build]
  cases normal d <;> cases normal x <;> cases normal y <;> rfl

theorem output_width (d x y : Term) :
    width (build d x y) = width (normal d) * (width (normal x) * width (normal y)) := by
  rw [built,law,trace_correct,trace_correct,shape_width,shape_width]

universe u

theorem read_built {R : Type u} (q : Term → R) (hq : Respects q) (d x y z : Term) :
    q (showForm (feed z (build d x y))) = q (law d x y ◇ z) := by
  rw [built]
  exact (hq _ _ (reduces (law d x y ◇ z))).symm

theorem prefix_count (r : Run) : (prefixes r).length = strokes r + 1 := by
  induction r <;> simp_all [prefixes,strokes]

theorem candidate_count (x : Form) : (candidates x).length = 1 + 2 * width x := by
  cases x <;> simp [width,candidates,prefix_count] <;> omega

theorem quick_pair (u v : Term) :
    Tells (PairOf u v) ↔ width (normal (v ◇ mirror u)) = 1 := by
  rw [two_settings,near,normal_iff,normal_iff]
  cases normal (v ◇ mirror u) with
  | mid => decide
  | pos r | neg r => cases r <;> simp [width,strokes,normal,feed,up,down]

def returned (d x y z : Term) : Form × Form × Form :=
  let inner := traceShape (normal x) (normal y)
  let outer := match normal d with
    | mid => mid
    | code => traceShape code inner
  (inner, outer, feed z outer)

theorem all_outputs {R : Type u} (q : Term → R) (hq : Respects q) (d x y z : Term) :
    (returned d x y z).1 = normal (act x y) ∧
    (returned d x y z).2.1 = normal (law d x y) ∧
    (returned d x y z).2.2 = normal (law d x y ◇ z) ∧
    q (showForm (returned d x y z).2.2) = q (law d x y ◇ z) := by
  have e : (returned d x y z).2.1 = normal (law d x y) := by
    simp only [returned,law,trace_correct]
    cases normal d <;> rfl
  have side : (returned d x y z).2.2 = normal (law d x y ◇ z) := congrArg (feed z) e
  exact ⟨(trace_correct x y).symm,e,side,by rw [side]; exact (hq _ _ (reduces _)).symm⟩

end Splitting
