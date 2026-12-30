import Matching.Trade

namespace Matching

/-- sec:example|Budgets in the first assignment -/
theorem first : [1*2,2*3,3*1] = [2,6,3] := by decide

/-- sec:example|Budgets in the second assignment -/
theorem second : [1*3,2*1,3*2] = [3,2,6] := by decide

/-- sec:example|All four binary pairs fit budget two -/
theorem affordable :
    ([(0,0),(0,1),(1,0),(1,1)] : List (ℕ × ℕ)).filter (fun p => p.1+p.2 ≤ 2) =
    [(0,0),(0,1),(1,0),(1,1)] := by decide

/-- sec:example|A tag separating the middle row distinguishes reports -/
theorem separated : ¬([2,1] : List ℕ).Perm [3,2] := by decide

end Matching
