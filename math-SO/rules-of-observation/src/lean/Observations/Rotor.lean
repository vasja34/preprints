import Observations.Rules

/-! Implementation of a rotating display on the original three trades.
A full turn is finite. The slots may show repeated marks. -/
namespace Observations.Rotor
open Signed

variable {U V : Type}

structure Wheel (U : Type) where
  forward : U → U
  back : U → U
  undo : ∀ x, back (forward x) = x
  redo : ∀ x, forward (back x) = x

def turn (W : Wheel U) : Term → U → U
  | .a, s => W.forward s
  | .b, s => W.back s
  | .c, s => s
  | .join x y, s => turn W y (turn W x s)

def showMark (W : Wheel U) (read : U → V) (start : U) (x : Term) :=
  read (turn W x start)

variable {x y : Term} (W : Wheel U)

theorem after_forward (x : Term) (s : U) :
    turn W x (W.forward s) = W.forward (turn W x s) := by
  induction x generalizing s with
  | b => exact (W.undo _).trans (W.redo _).symm
  | join x y i j => simp only [turn,i,j]
  | _ => rfl

theorem after_back (x : Term) (s : U) :
    turn W x (W.back s) = W.back (turn W x s) := by
  rw [← W.undo (turn W x (W.back s)),← after_forward,W.redo]

theorem interchange (x y : Term) (s : U) :
    turn W y (turn W x s) = turn W x (turn W y s) := by
  induction x generalizing s with
  | a => exact after_forward W y s
  | b => exact after_back W y s
  | c => rfl
  | join u v i j => simp only [turn,i,j]

theorem pointer (h : x ≃ₛ y) (s : U) : turn W x s = turn W y s := by
  induction h generalizing s with
  | refl => rfl
  | symm _ i => exact (i s).symm
  | trans _ _ i j => exact (i s).trans (j s)
  | pair _ _ i j => simp only [turn,i,j]
  | swap => exact interchange _ _ _ _
  | assoc => rfl
  | splitA => rfl
  | splitB => rfl
  | splitC => exact (W.undo _).symm

theorem valid_display (read : U → V) (start : U) (h : x ≃ₛ y) :
    showMark W read start x = showMark W read start y := congrArg read (pointer W h _)

def step : Nat → U → U
  | 0, s => s
  | n+1, s => W.forward (step n s)

def FullTurn (n : Nat) := 0 < n ∧ ∀ s, step W n s = s

theorem step_add (i j : Nat) (s : U) : step W (i+j) s = step W j (step W i s) := by
  induction j <;> simp_all [step]

theorem backward {n : Nat} (h : FullTurn W n) (s : U) : step W (n-1) s = W.back s := by
  have g := h.2 s
  have u := h.1
  rw [show n=n-1+1 by omega,step] at g
  exact (W.undo _).symm.trans (congrArg W.back g)

def advanceBy (n : Nat) : Term → Nat
  | .a => 1
  | .b => n-1
  | .c => 0
  | .join u v => advanceBy n u + advanceBy n v

theorem all_forward {n : Nat} (h : FullTurn W n) (x : Term) (s : U) :
    step W (advanceBy n x) s = turn W x s := by
  induction x generalizing s with
  | b => exact backward W h _
  | join _ _ i j => simp only [advanceBy,step_add,i,j,turn]
  | _ => rfl

def run : Nat → Term
  | 0 => .a
  | n+1 => run n ◇ .a

theorem run_steps (i : Nat) (s : U) : turn W (run i) s = step W (i+1) s := by
  induction i <;> simp_all [turn,step,run]

theorem wrap {n : Nat} (h : FullTurn W n) (k : Nat) (s : U) : step W (k*n) s = s := by
  induction k with
  | zero => rw [Nat.zero_mul,step]
  | succ k i => rw [Nat.succ_mul,step_add,i,h.2]

def forwardRun (n : Nat) (x : Term) (k : Nat) := advanceBy n x + (k+1)*n - 1

theorem long_run {n : Nat} (h : 0 < n) (x : Term) (k : Nat) : k ≤ forwardRun n x k := by
  have l := Nat.mul_le_mul_left (k+1) h
  rw [Nat.mul_one] at l
  unfold forwardRun; omega

theorem transfer {n : Nat} (h : FullTurn W n) (x : Term) (k : Nat) (s : U) :
    turn W (run (forwardRun n x k)) s = turn W x s := by
  have l := h.1
  have z : 0 < (k+1)*n := Nat.mul_pos (by omega) l
  rw [run_steps,forwardRun,Nat.sub_add_cancel (by omega),step_add,wrap W h,all_forward W h]

theorem same_start {n : Nat} (h : FullTurn W n) (x : Term) (k : Nat)
    (read : U → V) (s : U) (z : Term) :
    showMark W read s (run (forwardRun n x k) ◇ z) = showMark W read s (x ◇ z) := by
  rw [showMark,showMark,turn,turn,transfer W h]

end Observations.Rotor
