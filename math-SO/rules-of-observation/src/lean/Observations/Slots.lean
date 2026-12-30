import Observations.Rotor

/-! Realize a concrete list of slots and separate multiple chosen starts. -/
namespace Observations.Rotor
open Signed
variable {U V : Type} {n : Nat}

def nextSlot (x : Fin n) : Fin n :=
  if h : x.val+1 < n then ⟨x.val+1,h⟩ else ⟨0,by omega⟩

def prevSlot (x : Fin n) : Fin n :=
  if h : 0 < x.val then ⟨x.val-1,by omega⟩ else ⟨n-1,by omega⟩

def circle (n : Nat) : Wheel (Fin n) where
  forward := nextSlot
  back := prevSlot
  undo x := by
    apply Fin.ext
    unfold nextSlot
    split <;> unfold prevSlot <;> dsimp only <;> split <;> dsimp only <;> omega
  redo x := by
    apply Fin.ext
    unfold prevSlot
    split <;> unfold nextSlot <;> dsimp only <;> split <;> dsimp only <;> omega

theorem position (x : Fin n) (i : Nat) :
    (step (circle n) i x).val = (x.val+i)%n := by
  induction i with
  | zero => simp [step,Nat.mod_eq_of_lt x.isLt]
  | succ i ih =>
    rw [step,← Nat.add_assoc,← Nat.mod_add_mod,← ih]
    let y := step (circle n) i x
    change (nextSlot y).val = (y.val+1)%n
    unfold nextSlot
    split
    · rename_i h; exact (Nat.mod_eq_of_lt h).symm
    · rw [show y.val+1=n by omega,Nat.mod_self]

theorem one_turn (p : 0 < n) : FullTurn (circle n) n := by
  refine ⟨p,fun x => ?_⟩
  apply Fin.ext
  rw [position,Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]

def mark (s : List V) (pos : Fin s.length) := s.get pos

theorem slot_read (s : List V) (p : 0 < s.length) (i : Fin s.length) :
    showMark (circle s.length) (mark s) ⟨s.length-1,by omega⟩ (run i.val) = s.get i := by
  unfold showMark mark
  rw [run_steps]
  apply congrArg s.get
  apply Fin.ext
  rw [position]
  change (s.length-1+(i.val+1))%s.length = i.val
  rw [show s.length-1+(i.val+1)=i.val+s.length by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem run_distinct {i j : Nat} (h : run i ≃ₛ run j) : i = j := by
  let term : Nat → Run := Nat.rec Run.tip (fun _ t => .more t)
  have shape (k : Nat) : normal (run k) = Form.pos (term k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change up (normal (run k)) = _
      rw [ih]; rfl
  have e : Form.pos (term i) = Form.pos (term j) :=
    (shape _).symm.trans (((normal_iff _ _).mp h).trans (shape _))
  have inj (a b) (p : term a = term b) : a = b := by
    induction a generalizing b with
    | zero => cases b <;> cases p; rfl
    | succ a ih =>
      cases b with
      | zero => cases p
      | succ b =>
        have d : Run.more (term a) = Run.more (term b) := p
        exact congrArg Nat.succ (ih b (Run.more.inj d))
  exact inj _ _ (Form.pos.inj e)

inductive Matched (R : Term → Nat → Prop) : List Term → List Nat → Prop where
  | nil : Matched R [] []
  | cons {x i u s} : R x i → Matched R u s → Matched R (x::u) (i::s)

theorem many_starts (h : 0 < n) (xs : List Term) (lo : Nat) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ j ∈ ys, lo ≤ j) ∧
    Matched (fun x i => ∀ (W : Wheel U), FullTurn W n → ∀ s, turn W (run i) s = turn W x s)
      xs ys := by
  induction xs generalizing lo with
  | nil => exact ⟨[],by simp,by simp,.nil⟩
  | cons x xs ih =>
    let i := forwardRun n x lo
    obtain ⟨ys,d,f,a⟩ := ih (i+1)
    have l : i ∉ ys := fun e => Nat.not_succ_le_self i (f _ e)
    refine ⟨i::ys,List.nodup_cons.mpr ⟨l,d⟩,?_,.cons (fun W g => transfer W g x lo) a⟩
    intro j e
    have b : lo ≤ i := long_run h x lo
    rcases List.mem_cons.mp e with rfl|v
    · exact b
    have := f j v; omega

end Observations.Rotor
