import SplitArithmetic.Residues

/-! Composition of two strategies after one Boolean test. -/
namespace SplitArithmetic.Cost

def fork (q : Ask) (f : ℤ → Program) : Program := fun w =>
  match w.getLast? with
  | none => .inr q
  | some x => f x w.dropLast

theorem fork_eq (q : Ask) (f : ℤ → Program) (w : List ℤ) (a : ℤ) :
    fork q f (w++[a]) = f a w := by
  simp [fork]

variable {m : ℤ} {T : Op} {P : Program} {w : List ℤ} {q : Ask} {f : ℤ → Program}
  {L : List Ask} {b : Bool} {a : ℤ}

theorem inside (s : Run m T (f a) w L b) :
    Run m T (fork q f) (w++[a]) L b := by
  induction s with
  | output h => exact .output (by rw [fork_eq,h])
  | step h _ ih => exact .step (by rw [fork_eq,h]) ih

def solves (m : ℤ) (T : Op) (P : Program) (B : ℕ) :=
  ∃ L b, Run m T P [] L b ∧ (b=true ↔ reachAll T up) ∧ paid L ≤ B

variable {D : Data} {H B : ℕ} {i j : Index D}

theorem charge (s : ∀ T, promise D H T → solves D.m T P B) : charged D H P B := by
  constructor
  · intro T t
    obtain ⟨_,_,v,r,_⟩ := s T t
    exact ⟨⟨_,_,v⟩,fun _ _ g => (unique g v).2.symm ▸ r⟩
  intro T t L b u
  obtain ⟨_,_,v,_,e⟩ := s T t
  rwa [(unique u v).1]

theorem then_solve (s : solves m T (f (reply m T q)) B) :
    solves m T (fork q f) (price q + B) := by
  obtain ⟨L,b,r,e,h⟩ := s
  refine ⟨q::L,b,.step rfl (inside r),e,?_⟩
  simpa [paid] using Nat.add_le_add_left h (price q)

theorem root_answer (a : admits (atRoot i) T) :
    reply D.m T (.test j.val 1 one_pos) = 1 ↔ i=j := by
  have u : shifted D.m T j.val 1 ↔ i=j := by
    change shifted (atRoot i).m T j.val 1 ↔ i=j
    rw [one a]
    constructor
    · intro e
      have h : j.val % D.m = i.val % D.m := Int.modEq_iff_dvd.mpr e
      rw [normalized,normalized] at h
      exact Subtype.ext h.symm
    rintro rfl
    simp [atRoot]
  simp [reply,u]

theorem inactive (t : promise (atRoot i) H T) (n : i ∉ active D H) : reachAll T up := by
  by_contra g
  obtain ⟨z,w,_⟩ := find_prime t g
  exact n (belongs.mpr (Finset.card_pos.mpr ⟨z,w⟩))

theorem skip (t : promise (atRoot i) H T) (n : i ∉ active D H) (j : Index D) :
    solves D.m T (fixed (questions (atRoot j) H)) (toll H j) := by
  obtain ⟨b,v,y⟩ := fixed_run D.m T (questions (atRoot j) H) [] [] rfl
  have r := inactive t n
  have e := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp ((at_unit _).mp r)
  refine ⟨_,b,v,iff_of_true (y.mpr ⟨by simp,?_⟩) r,(price_questions _ _).le⟩
  simp only [questions,List.forall_mem_map,Finset.mem_toList]
  rintro ⟨p,x⟩ s
  have z := (listed.mp s).1.one_lt
  have a : max 1 (p:ℤ) = p := by omega
  have u : ¬ shifted D.m T x p :=
    fun w => silent e (by omega) (by omega) ((shift_arithmetic _ _ _ _).mp w).1
  simp [question,a,reply,u]

theorem ask_own (t : promise (atRoot i) H T) :
    solves D.m T (fixed (questions (atRoot i) H)) (toll H i) := by
  obtain ⟨b,r,g⟩ := list_decides t
  exact ⟨_,b,r,g,(price_questions _ _).le⟩

end SplitArithmetic.Cost
