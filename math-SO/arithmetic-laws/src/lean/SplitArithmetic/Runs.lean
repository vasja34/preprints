import SplitArithmetic.Rivals

/-! Charge only Boolean questions. The decision program receives the
entire list of earlier answers, most recent first. -/
namespace SplitArithmetic.Cost
open Finset

def price : Ask → ℕ
  | .measure _ _ => 0
  | .test _ _ _ => 1

def paid (L : List Ask) := (L.map price).sum

inductive Run (m : ℤ) (T : Op) (P : Program) : List ℤ → List Ask → Bool → Prop
  | output {w b} (h : P w = .inl b) : Run m T P w [] b
  | step {w b q L} (h : P w = .inr q) (s : Run m T P (reply m T q :: w) L b) :
      Run m T P w (q::L) b

def Correct (D : Data) (H : ℕ) (P : Program) :=
  ∀ T, promise D H T →
    (∃ L b, Run D.m T P [] L b) ∧
    ∀ L b, Run D.m T P [] L b → (b = true ↔ reachAll T up)

def charged (D : Data) (H : ℕ) (P : Program) (B : ℕ) :=
  Correct D H P ∧ ∀ T, promise D H T → ∀ L b, Run D.m T P [] L b → paid L ≤ B

variable {m : ℤ} {T U : Op} {P : Program} {w : List ℤ} {L : List Ask} {b : Bool}

theorem unique (s : Run m T P w L b) {L' : List Ask} {b' : Bool}
    (e : Run m T P w L' b') : L=L' ∧ b=b' := by
  induction s generalizing b' L' with
  | output h =>
    cases e with
    | output g => exact ⟨rfl,Sum.inl.inj (h.symm.trans g)⟩
    | step g _ => rw [h] at g;contradiction
  | @step _ _ q v h _ ih =>
    cases e with
    | output g => rw [h] at g;contradiction
    | @step _ _ r t g y =>
      obtain rfl := Sum.inr.inj (h.symm.trans g)
      obtain ⟨k,a⟩ := ih y
      exact ⟨by rw [k],a⟩

theorem imitate (s : Run m T P w L b)
    (g : ∀ j ∈ L, reply m T j = reply m U j) : Run m U P w L b := by
  induction s with
  | output h => exact .output h
  | @step _ _ q l h _ ih =>
    refine .step h ?_
    rw [← g q (List.mem_cons_self ..)]
    exact ih fun j e => g j (List.mem_cons_of_mem _ e)

def tested (m : ℤ) (L : List Ask) := (L.filterMap (key m)).toFinset

theorem test_cost (m : ℤ) (L : List Ask) : (tested m L).card ≤ paid L := by
  unfold tested
  apply le_trans (List.toFinset_card_le _)
  induction L with
  | nil => exact le_rfl
  | cons j l ih =>
    have h : paid (j :: l) = price j + paid l := by simp [paid]
    rw [h]
    cases j with
    | measure => simpa [price,key,List.filterMap_cons] using ih
    | test =>
      rw [List.filterMap_cons, key, List.length_cons,price]
      omega

variable {D : Data} {H : ℕ}

theorem must_test (c : Correct D H P) (u : promise D H T) (e : reachAll T up)
    (s : Run D.m T P [] L b) : pool D H ⊆ tested D.m L := by
  rintro ⟨p,r⟩ a
  by_contra n
  have f : Run D.m (candidate D p r) P [] L b := by
    apply imitate s
    intro j t
    by_contra v
    exact n (List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨j,t,unique_reply u.1 e a j v⟩))
  have y := ((c T u).2 _ _ s).mpr e
  have g := alternative a
  exact g.2 (((c _ g.1).2 _ _ f).mp y)

theorem cost_lower (c : Correct D H P) (u : promise D H T) (e : reachAll T up)
    (s : Run D.m T P [] L b) : (pool D H).card ≤ paid L :=
  (card_le_card (must_test c u e s)).trans (test_cost _ _)

end SplitArithmetic.Cost
