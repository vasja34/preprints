import Splitting.Runs

/-! Search only through written prefixes of the result, in both directions. -/
namespace Splitting
open Term Form Run

def prefixes : Run → List Run
  | tip => [tip]
  | more r => more r :: prefixes r

theorem own_prefix (r : Run) : r ∈ prefixes r := by
  cases r <;> simp [prefixes]

theorem stays_prefix (r s w : Run) (h : w ∈ prefixes r) :
    w ∈ prefixes (stitch r s) := by
  induction s with
  | tip => exact List.mem_cons_of_mem _ h
  | more _ ih => exact List.mem_cons_of_mem _ ih

theorem bounded_code (r s : Run) : s ∈ prefixes (copiesOf r s) := by
  induction r with
  | tip => exact own_prefix _
  | more r ih => exact stays_prefix _ _ _ ih

def candidates : Form → List Form
  | mid => [mid]
  | pos r | neg r => mid :: (prefixes r).map pos ++ (prefixes r).map neg

theorem matching_candidate (d p : Form) :
    ∃ v ∈ candidates (traceShape d p), traceShape d v = traceShape d p := by
  cases d with
  | mid => exact ⟨mid,by simp [traceShape,candidates],rfl⟩
  | pos r | neg r =>
    cases p with
    | mid => exact ⟨mid,by simp [traceShape,candidates],rfl⟩
    | pos s => exact ⟨pos s,by simp [traceShape,candidates,bounded_code],rfl⟩
    | neg s => exact ⟨neg s,by simp [traceShape,candidates,bounded_code],rfl⟩

def allPrefixes (d x : Term) : Bool :=
  (candidates (normal x)).any fun p => decide (traceShape (normal d) p = normal x)

theorem all_prefixes_iff (d x : Term) :
    allPrefixes d x = true ↔ ∃ p, act d p ≃ₛ x := by
  simp only [allPrefixes,List.any_eq_true,decide_eq_true_eq,normal_iff,trace_correct]
  constructor
  · rintro ⟨p,_,h⟩
    exact ⟨showForm p,by rw [normal_show]; exact h⟩
  · rintro ⟨p,h⟩
    rw [← h]
    exact matching_candidate _ _

def reachable (d x : Term) : Bool :=
  if normal x = mid then true
  else if normal d = mid then false
  else allPrefixes d x

theorem reachable_iff (d x : Term) :
    reachable d x = true ↔ ∃ p, act d p ≃ₛ x := by
  unfold reachable
  split
  · rename_i e
    exact ⟨fun _ => ⟨c,(act_neutral _).trans ((normal_iff x c).mpr e).symm⟩, fun _ => rfl⟩
  · rename_i h
    split
    · rename_i e
      refine ⟨fun bad => Bool.noConfusion bad,?_⟩
      rintro ⟨p,hp⟩
      have k := (normal_iff _ _).mp hp.symm
      rw [trace_correct,e] at k
      exact False.elim (h k)
    · exact all_prefixes_iff d x

end Splitting
