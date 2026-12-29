import Std

/-! Positive repetitions. Neither an empty term nor a nullary operation is assumed. -/
namespace Splitting.Repetition

inductive Word where
  | var
  | pair (x y : Word)
open Word

def size : Word → Nat
  | var => 1
  | pair x y => size x + size y

def substitute : Word → Word → Word
  | var, t => t
  | pair x y, t => pair (substitute x t) (substitute y t)

theorem positive (t : Word) : 0 < size t := by
  induction t <;> simp only [size] <;> omega

def chain : Nat → Word
  | 0 => var
  | n+1 => pair (chain n) var

theorem size_chain (n : Nat) : size (chain n) = n + 1 := by
  induction n <;> simp_all [size,chain]

theorem size_sub (s t : Word) : size (substitute s t) = size s * size t := by
  induction s <;> simp_all [substitute,size,Nat.add_mul]

variable {U : Type} (op : U → U → U)

def evaluate : Word → U → U
  | var, a => a
  | pair x y, a => op (evaluate x a) (evaluate y a)

theorem composition (s t : Word) (a : U) :
    evaluate op (substitute s t) a = evaluate op s (evaluate op t a) := by
  induction s <;> simp_all [substitute,evaluate]

def Power : Prop :=
  ∀ s t, size s = size t → ∀ a, evaluate op s a = evaluate op t a

def Separated : Prop :=
  ∀ n m : Nat, n ≠ m → ∃ a, evaluate op (chain n) a ≠ evaluate op (chain m) a

def LengthLaw : Prop :=
  ∀ s t, (∀ a, evaluate op s a = evaluate op t a) ↔ size s = size t

theorem criterion : LengthLaw op ↔ Power op ∧ Separated op := by
  constructor
  · intro h
    refine ⟨fun s t e => (h s t).mpr e, fun n m ne => ?_⟩
    apply Classical.byContradiction
    intro g
    have k := (h (chain n) (chain m)).mp (fun a => Classical.byContradiction
      (fun bad => g ⟨a,bad⟩))
    rw [size_chain,size_chain] at k
    omega
  · rintro ⟨hp,hs⟩ s t
    refine ⟨fun e => ?_, hp s t⟩
    have p := positive s
    have q := positive t
    have u := hp s (chain (size s-1)) (by rw [size_chain]; omega)
    have v := hp t (chain (size t-1)) (by rw [size_chain]; omega)
    by_cases h : size s-1 = size t-1
    · omega
    · obtain ⟨a, ha⟩ := hs _ _ h
      exact False.elim (ha ((u a).symm.trans ((e a).trans (v a))))

theorem named_length (label : Word → Nat) (one : label var = 1)
    (add : ∀ s t, label (pair s t) = label s + label t) (t : Word) :
    label t = size t := by
  induction t <;> simp_all [size]

/-- A second rule. Four values distinguish the transient from the two-cycle. -/
inductive Count where
  | e | x | even | odd
  deriving DecidableEq

open Count

def plus : Count → Count → Count
  | e, u => u
  | u, e => u
  | even, even | odd, odd | odd, x | x, odd | x, x => even
  | _, _ => odd

theorem countermodel :
    (∀ u v, plus u v = plus v u) ∧
    (∀ u v w, plus (plus u v) w = plus u (plus v w)) ∧
    plus e e = e ∧ plus x e = x ∧ plus x x = even ∧ plus x even = odd ∧
    plus x odd = even ∧ odd ≠ x := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,by decide⟩
  · intro u v; cases u <;> cases v <;> rfl
  · intro u v w; cases u <;> cases v <;> cases w <;> rfl

def cycle (n : Nat) : Count := if n % 2 = 1 then even else odd

theorem walk (n : Nat) :
    evaluate plus (chain (n+1)) x = cycle (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change plus (evaluate plus (chain (n+1)) x) x = _
    rw [ih]
    unfold cycle
    split <;> split <;> first | rfl | omega

theorem forced_cycle {V : Type} (f : V → V → V) (a y z : V)
    (hy : y = f a a) (hz : z = f y a) (extra : y = f z a) (n : Nat) :
    evaluate f (chain (n+1)) a = if (n+1)%2 = 1 then y else z := by
  induction n with
  | zero => exact hy.symm
  | succ n ih =>
    change f (evaluate f (chain (n+1)) a) a = _
    rw [ih]
    split <;> split <;> first | exact hz.symm | exact extra.symm | omega

theorem cancellation {V : Type} (f : V → V → V) (cancel : ∀ u v w, f u w = f v w → u = v)
    (a y z : V) (hy : y = f a a) (extra : y = f z a) : a = z :=
  cancel a z a (hy.symm.trans extra)

end Splitting.Repetition
