import Sliding.Boundary

namespace Sliding
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- sec:question|The first notebook resolves G and the second C -/
theorem notebooks : middle 19 1 = 3 ∧ middle 19 16 = 1 := by decide +kernel

/-- sec:question|All possible last letters give the printed two answers -/
theorem strips : ∀ d : Fin 4, code 2 3 1 = 19 ∧ code 3 1 d = 1 ∧
    code 0 1 1 = 19 ∧ code 1 1 d = 16 := by decide +kernel

/-- sec:example|Shared flanks leave the lost middle reply undetectable -/
theorem missing : code 2 2 0 = 14 ∧ code 2 2 1 = 14 ∧ code 2 0 0 = 9 ∧
    code 2 1 0 = 20 ∧ code 0 0 2 = 12 ∧ code 1 0 2 = 12 := by decide +kernel

/-- sec:example|Both short pieces ER and RA occur -/
theorem pieces : code 3 2 3 = 5 ∧ code 2 3 2 = 18 ∧
    code 1 3 1 = 18 ∧ code 3 1 0 = 1 := by decide +kernel

/-- sec:example|No standard five-letter word gives ERA -/
theorem absent : ∀ a b c d e : Fin 4, code a b c = 5 → code b c d = 18 →
    code c d e ≠ 1 := by decide +kernel

/-- sec:example|Only CTG changes between the standard row and row twelve -/
def dozen (a b c : Fin 4) : ℕ :=
  if a == 1 && b == 0 && c == 3 then 19 else code a b c

/-- sec:example|Extra serine case for CTG in table twelve -/
def twelveRead (u v : ℕ) : Fin 4 :=
  if u == 19 && [0,3,23].contains v then 0 else middle u v

/-- sec:example|A modified formula still recovers the second base on row twelve -/
theorem dozen_middle : ∀ a b c d : Fin 4, twelveRead (dozen a b c) (dozen b c d) = b := by
  decide +kernel

/-- sec:example|The two triples of SL star D both occur in row twelve -/
theorem dozen_pieces : dozen 0 1 0 = 19 ∧ dozen 1 0 2 = 12 ∧ dozen 0 2 2 = 0 ∧
    dozen 0 0 3 = 12 ∧ dozen 0 3 2 = 0 ∧ dozen 3 2 0 = 4 := by decide +kernel

/-- sec:example|The whole four-reply record fails on row twelve -/
theorem dozen_fails : ∀ a b c d e f : Fin 4, dozen a b c = 19 → dozen b c d = 12 →
    dozen c d e = 0 → dozen d e f ≠ 4 := by decide +kernel

/-- thm:groups|Four sense groups t c a g with a separate stop -/
def group (u : ℕ) : ℕ :=
  if u == 0 then 4 else if [6,9,12,13,22].contains u then 0
  else if [3,4,5,16,20,23].contains u then 1
  else if [1,8,11,14,17,25].contains u then 2 else 3

/-- thm:groups|Decode a base from a row selector and two grouped replies -/
def rowStep (before now after : ℕ) : ℕ :=
  if before == 0 then
    if now == 4 then (if after == 1 then 3 else 2)
    else if now == 3 then 1 else if now == 1 then 3 else now
  else if before == 3 then
    if now == 2 then 1 else if now == 1 then 2 else now
  else now

/-- thm:groups|Use four marks to select the row and recover base four -/
def groupedRead (w x y z : ℕ) := rowStep (if w == 0 then rowStep 0 x y else x) y z

/-- thm:groups|The printed four-group hand rule succeeds on all 4096 six-letter words -/
theorem grouped_inverse : ∀ a b c d e f : Fin 4,
    groupedRead (group (code a b c)) (group (code b c d))
      (group (code c d e)) (group (code d e f)) = d.val := by decide +kernel

end Sliding
