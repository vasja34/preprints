import Observations.NoDirection

/-! A test for the absence of B in every representative. Only the
ordinary marker and side translations of the question grammar are used. -/
namespace Observations.Examples

def loneB (m : Nat) : Query Bool :=
  .both (block 1) (.move m [A] (compile (balanced m)))

def missingB (m : Nat) : Query Bool :=
  .neg (either (loneB m) (.parts (loneB m) .top))

def bead (b : Bool) : Obj Bool := ⟨0,[b],by simp⟩

variable {m t : Nat} {x : Obj Bool}

theorem lone_cost (hm : 2 ≤ m) (h : m+2 ≤ 2^t) :
    Allowed AnySide (m+2) t (loneB m) :=
  .both (.raise (block_budget _ (by decide : 0 < 1)
    (by rw [show slots 1 = 2 by decide]; omega : slots 1 ≤ 2^t)) (by omega) (Nat.le_refl _))
    (.move _ _ (fun _ _ => trivial) (compile_allowed (balanced_plan hm h) _))

theorem missing_cost (hm : 2 ≤ m) (h : 2 * slots (m+1) ≤ 2^t) :
    Allowed AnySide (m+3) t (missingB m) := by
  have := slots_big (m+1)
  cases t with
  | zero => rw [Nat.pow_zero] at h; omega
  | succ t =>
    rw [Nat.pow_succ] at h
    have f := lone_cost hm (by omega : m+2 ≤ 2^t)
    exact .neg (either_admit (.raise f (by omega) (Nat.le_succ _))
      (Allowed.parts (a:=m+2) (b:=1) f (.raise .top (Nat.le_refl _) (Nat.zero_le _))))

theorem lone_correct (hm : 2 ≤ m) : Yes first m (loneB m) x ↔ x = bead B := by
  simp only [loneB,Yes,block_read first (by decide : 0 < 1) (by omega : 1 < m),
    reads_balanced first hm]
  constructor
  · rintro ⟨p,⟨y,g,h⟩⟩
    have e := g.1
    change y.level = x.level + m at e
    have l := (short_spelling p (by omega)).2
    unfold size at h l
    have z : x.level = 0 := by omega
    have s := preserved (same_state g)
    rw [show y.side = [] from List.eq_nil_of_length_eq_zero (by omega)] at s
    obtain ⟨i,u⟩ := List.length_eq_one_iff.mp (by omega : x.side.length = 1)
    change balance [] = balance (x.side ++ [A]) at s
    rw [u] at s
    cases x with
    | mk k w hw =>
      change k = 0 at z
      change w = [i] at u
      subst k w
      cases i
      · rfl
      · exact False.elim ((by decide : balance [] ≠ balance ([true] ++ [A])) s)
  · rintro rfl
    refine ⟨⟨_,same_refl _,rfl⟩,markers m (by omega),?_,Nat.add_zero _⟩
    exact (high_iff (by omega : m ≤ m)).mpr
      ⟨(Nat.zero_add m).symm,balance_iff.mpr rfl⟩

theorem missing_correct (hm : 2 ≤ m) :
    Yes first m (missingB m) x ↔ x.level < m ∧ B ∉ x.side := by
  rw [missingB,Yes,either_read,lone_correct hm]
  constructor
  · intro h
    have l : x.level < m := by
      apply Nat.lt_of_not_ge
      intro q
      obtain ⟨b,e⟩ := complete_factor first x (bead B) q (Nat.zero_le _)
      exact h (.inr ⟨_,b,e,(lone_correct hm).mpr rfl,trivial⟩)
    refine ⟨l,?_⟩
    intro e
    obtain ⟨s,t,eq⟩ := List.append_of_mem e
    by_cases u : 0 < x.level + (s++t).length
    · let b : Obj Bool := ⟨x.level,s++t,u⟩
      have a : (plus (bead B) b).level = x.level := Nat.zero_add _
      refine h (.inr ⟨bead B,b,(low_iff (by omega : (plus (bead B) b).level < m)).mpr
        ⟨a,?_⟩,(lone_correct hm).mpr rfl,trivial⟩)
      change (B::(s++t)).Perm x.side
      rw [eq]
      exact List.perm_middle.symm
    · rw [List.length_append] at u
      have es := List.eq_nil_of_length_eq_zero (by omega : s.length = 0)
      have et := List.eq_nil_of_length_eq_zero (by omega : t.length = 0)
      rw [es,et] at eq
      apply h
      apply Or.inl
      cases x with
      | mk c w h =>
        change ¬0 < c + _ at u
        change w = [B] at eq
        have e0 : c = 0 := by omega
        subst c w
        rfl
  · rintro ⟨l,h⟩ (rfl|⟨a,b,d,g,_⟩)
    · exact h (by simp [bead])
    · have f := d.1
      have e := ((low_iff (by omega : (plus a b).level < m)).mp d).2
      have t := (lone_correct hm).mp g
      exact h (e.mem_iff.mp (by simp [plus,t,bead]))

end Observations.Examples
