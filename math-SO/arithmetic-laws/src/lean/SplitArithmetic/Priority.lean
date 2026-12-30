import SplitArithmetic.Residues

/-! On a cyclic input all tests of modulus above one fail. The sets
of distinct unit-modulus tests up to first success are nested. -/
namespace SplitArithmetic.Cost
open Finset

def hit (m : ℤ) : Ask → Option ℤ
  | .measure _ _ => none
  | .test x k _ => if k=1 then some (x%m) else none

def prior (m s : ℤ) : List Ask → Finset ℤ
  | [] => ∅
  | q::L => match hit m q with
    | none => prior m s L
    | some x => insert x (if s=x then ∅ else prior m s L)

variable {D : Data} {i j : Index D} {L K : List Ask} {q : Ask} {w : List ℤ} {P : Program}
  {b b' : Bool} {m x s : ℤ}

theorem hit_key (h : hit m q = some x) : key m q = some (1,x) := by
  cases q with
  | measure => contradiction
  | test r k e =>
    by_cases t : k = 1
    · subst k;simpa [key] using congrArg (fun x : ℤ => some ((1:ℕ),x)) (by
        simpa [hit] using h : r%m = x)
    simp [hit,t] at h

theorem first_tests (h : x ∈ prior m s L) : (1,x) ∈ tested m L := by
  simp only [tested,List.mem_toFinset,List.mem_filterMap]
  induction L with
  | nil => simp [prior] at h
  | cons q L ih =>
    by_cases a : hit m q = some x
    · exact ⟨q,List.mem_cons_self ..,hit_key a⟩
    have z : x ∈ prior m s L := by
      rw [prior] at h
      split at h
      · exact h
      next y u =>
        have n : x ≠ y := fun e => a (e.symm ▸ u)
        have f := (mem_insert.mp h).resolve_left n
        split at f
        · contradiction
        exact f
    obtain ⟨r,v,t⟩ := ih z
    exact ⟨r,List.mem_cons_of_mem _ v,t⟩

theorem missed (h : s ∉ prior m s L) : ∀ q ∈ L, hit m q ≠ some s := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have g : hit m q ≠ some s := by
      intro a
      simp [prior,a] at h
    refine List.forall_mem_cons.mpr ⟨g,ih ?_⟩
    cases v : hit m q with
    | none => simpa [prior,v] using h
    | some y =>
      have n : s ≠ y := fun e => g (e.symm ▸ v)
      simpa [prior,v,n] using h

theorem both_miss (u : hit D.m q ≠ some i.val) (v : hit D.m q ≠ some j.val) :
    reply D.m (base (atRoot i)) q = reply D.m (base (atRoot j)) q := by
  cases q with
  | measure x y =>
    have e := (starting (atRoot i)).1.2.1
    have f := (starting (atRoot j)).1.2.1
    have d := (same_readings _ _).mpr ⟨e.1.trans f.1.symm,e.2.trans f.2.symm⟩
    simp [reply,d]
  | test x k h =>
    have a (l : Index D) (g : hit D.m (.test x k h) ≠ some l.val) :
        ¬ shifted D.m (base (atRoot l)) x k := by
      intro e
      obtain ⟨y,z⟩ := (shift_arithmetic _ _ _ _).mp e
      have d : k=1 := le_antisymm (Int.le_of_dvd one_pos y) h
      subst k
      change D.m*1 ∣ l.val-x at z
      rw [mul_one] at z
      have t : x % D.m = l.val % D.m := Int.modEq_iff_dvd.mpr z
      exact g (by simp [hit,t,normalized])
    simp [reply,a i u,a j v]

theorem nested (r : Run D.m (base (atRoot i)) P w L b)
    (t : Run D.m (base (atRoot j)) P w K b') :
    prior D.m i.val L ⊆ prior D.m j.val K ∨ prior D.m j.val K ⊆ prior D.m i.val L := by
  induction r generalizing K b' with
  | output => exact .inl (empty_subset _)
  | @step w b q L h _ ih =>
    cases t with
    | output g => rw [h] at g;contradiction
    | @step _ _ s K g z =>
      obtain rfl := Sum.inr.inj (h.symm.trans g)
      rw [prior,prior]
      by_cases e : hit D.m q = some i.val
      · left; simp [e]
      by_cases f : hit D.m q = some j.val
      · right; simp [f]
      rw [← both_miss e f] at z
      cases a : hit D.m q with
      | none => exact ih z
      | some x =>
        have u : i.val ≠ x := fun w => e (w.symm ▸ a)
        have v : j.val ≠ x := fun w => f (w.symm ▸ a)
        simp only [u,v,↓reduceIte]
        exact (ih z).imp (insert_subset_insert _) (insert_subset_insert _)

end SplitArithmetic.Cost
