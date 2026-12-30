import Observations.TrialLaw

/-! The exact fixed selection criterion. Each occurrence of a physical
address is charged once for this criterion, even in a repeated list. -/
namespace Observations.Trials
open Handle

def outerCount (H : List Handle) :=
  ([lp,lm,rp,rm].filter (fun h => h ∈ H)).length
def middleCount (H : List Handle) :=
  ([mp,mm].filter (fun h => h ∈ H)).length

def Enough (H : List Handle) :=
  outerCount H = 4 ∨ (2 ≤ outerCount H ∧ 1 ≤ middleCount H)

def agrees (H : List Handle) (f g : Handle → Reply) := ∀ i ∈ H, f i = g i

def checkFixed (H : List Handle) (answers : List Reply) :=
  decide (answers = H.map firstLine ∨ answers = H.map secondLine)

variable {H : List Handle} {s : Device} {f g : Handle → Reply}

theorem count_outer (H : List Handle) : outerCount H =
    (if lp ∈ H then 1 else 0) + (if lm ∈ H then 1 else 0) +
    (if rp ∈ H then 1 else 0) + (if rm ∈ H then 1 else 0) := by
  by_cases a : lp ∈ H <;> by_cases b : lm ∈ H <;> by_cases c : rp ∈ H <;> by_cases d : rm ∈ H <;>
    simp [outerCount,a,b,c,d]

theorem count_mid (H : List Handle) :
    middleCount H = (if mp ∈ H then 1 else 0) + (if mm ∈ H then 1 else 0) := by
  by_cases a : mp ∈ H <;> by_cases b : mm ∈ H <;> simp [middleCount,a,b]

theorem fixed_match : H.map f = H.map g ↔ agrees H f g := by
  induction H with
  | nil => simp [agrees]
  | cons a s ih => simp only [List.map_cons,List.cons.injEq,ih,agrees,List.forall_mem_cons]

theorem enough_first (p : Enough H) :
    ((lm ∈ H ∨ rp ∈ H) ∧ ((mp ∈ H ∨ mm ∈ H) ∨ (lp ∈ H ∧ rm ∈ H))) ∨
    (lp ∈ H ∧ rm ∈ H ∧ (mp ∈ H ∨ mm ∈ H)) := by
  rw [Enough,count_outer,count_mid] at p
  by_cases a : lp ∈ H <;> by_cases b : lm ∈ H <;> by_cases c : rp ∈ H <;> by_cases d : rm ∈ H <;>
    simp [a,b,c,d] at p ⊢ <;> first | omega | by_cases i : mp ∈ H <;> by_cases j : mm ∈ H <;> simp_all

theorem enough_second (p : Enough H) :
    ((rm ∈ H ∨ lp ∈ H) ∧ ((mp ∈ H ∨ mm ∈ H) ∨ (rp ∈ H ∧ lm ∈ H))) ∨
    (rp ∈ H ∧ lm ∈ H ∧ (mp ∈ H ∨ mm ∈ H)) := by
  rw [Enough,count_outer,count_mid] at p
  by_cases a : lp ∈ H <;> by_cases b : lm ∈ H <;> by_cases c : rp ∈ H <;> by_cases d : rm ∈ H <;>
    simp [a,b,c,d] at p ⊢ <;> first | omega | by_cases i : mp ∈ H <;> by_cases j : mm ∈ H <;> simp_all

end Observations.Trials
