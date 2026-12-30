import Observations.Charges
import Observations.Balanced

/-! One more leaf. Home and states with a representative of at most one
side letter generate the exact language at the next width. -/
namespace Observations
variable {α : Type} {m k t i j : Nat} {q r : Query α} {P : α → Prop}
variable {x y a b : Obj α} {M : Menu α}

def UnitRange (M : Menu α) (s : List α) : Prop :=
  ∃ w, w.length ≤ 1 ∧ State M w s

def twoCaps {α : Type} (m t : Nat) : Query α :=
  .parts (.neg (atLeast t ((m+1)/2+1))) (.neg (atLeast t (m+1-(m+1)/2+1)))

theorem cap_budget (P : α → Prop) (h : m+3 ≤ 2^(t+1)) :
    Allowed P (m+3) (t+1) (twoCaps m t) := by
  rw [Nat.pow_succ] at h
  have l := enough P (Nat.succ_pos ((m+1)/2)) (by omega : (m+1)/2+1 ≤ 2^t)
  have r := enough P (Nat.succ_pos (m+1-(m+1)/2)) (by omega : m+1-(m+1)/2+1 ≤ 2^t)
  exact .raise (.parts (.neg l) (.neg r)) (by omega) (Nat.le_refl _)

theorem cap_read (hm : 2 ≤ m) (h : m+3 ≤ 2^(t+1)) (f : x.level=m) :
    Yes M m (twoCaps m t) x ↔ UnitRange M x.side := by
  rw [Nat.pow_succ] at h
  simp only [twoCaps,Yes,enough_iff M m (Nat.succ_pos ((m+1)/2)) (by omega : (m+1)/2+1 ≤ 2^t),
    enough_iff M m (Nat.succ_pos (m+1-(m+1)/2)) (by omega : m+1-(m+1)/2+1 ≤ 2^t)]
  constructor
  · rintro ⟨a,b,g,l,r⟩
    have e : a.level + b.level = x.level := g.1
    refine ⟨a.side ++ b.side,?_,same_state g⟩
    rw [List.length_append]
    unfold Long size at *
    omega
  rintro ⟨w,i,j⟩
  let a := markers (α:=α) ((m+1)/2) (by omega)
  let b := atLevel (m-(m+1)/2) (by omega) w
  have l : (plus a b).level = x.level := by dsimp [plus,a,b,markers,atLevel]; omega
  refine ⟨a,b,(high_iff (by omega : m ≤ (plus a b).level)).mpr ⟨l,?_⟩,?_,?_⟩
  · exact j
  · simp [Long,size,a,markers]; omega
  simp [Long,size,b,atLevel]; omega

theorem no_extra_depth (h : 2^t ≤ m+2) :
    Allowed P (m+3) t q ↔ Allowed P (m+2) t q :=
  ⟨fun a => .raise (tighten a) (by omega) (Nat.le_refl _),
   fun a => .raise a (by omega) (Nat.le_refl _)⟩

theorem grow_factor (g : m ≤ y.level) (e : a.level + b.level = y.level)
    (i : Nat) : ∃ z, Same M m (plus a z) y ∧ i ≤ size z := by
  obtain ⟨w,p,eq⟩ := complement M a.side y.side
  obtain ⟨v,f,h⟩ := extend_word M w (i+1)
  let z : Obj α := ⟨b.level,v,by omega⟩
  have l : (plus a z).level = y.level := e
  refine ⟨z,(high_iff (by omega : m ≤ (plus a z).level)).mpr ⟨l,?_⟩,?_⟩
  · exact (before_word a.side h).chain eq
  change i ≤ b.level + v.length
  omega

theorem change_long (p : Allowed P i t q) (bd : i ≤ m+1) (g : m ≤ y.level)
    (e : a.level + b.level = y.level) (l : Long m i a)
    (h : Yes M m q a) (f : Yes M m r b) : Yes M m (.parts q r) y := by
  obtain ⟨z,s,k⟩ := grow_factor (M:=M) (a:=b) (b:=a) g (by omega) i
  have u : Near m i a z := .inl ⟨l,.inr k⟩
  exact ⟨z,b,same_trans (swap_parts _ _) s,(early p bd u).mp h,f⟩

end Observations
