import Observations.ListBridge
import Observations.Spelling

/-! Eliminate the auxiliary name E. One of its expansions is m markers.
Its other expansions retain E and append a permitted packet. -/
namespace Observations.Presentation
open Deduction Tables

inductive Name (α : Type) where
  | mark
  | side (a : α)
  | aux

open Name
variable {α : Type}

inductive Declare (M : Menu α) (m : Nat) : Name α → List (Name α) → Prop where
  | markers : Declare M m aux (List.replicate m mark)
  | packet {p} : p ∈ M.packets → Declare M m aux (aux :: p.map side)

def wt (m : Nat) : Name α → Nat
  | mark => 1
  | side _ => 0
  | aux => m

def readSide : Name α → Option α
  | side a => some a
  | _ => none

def grade (m : Nat) (s : List (Name α)) := (s.map (wt m)).sum
def lettersOnly (s : List (Name α)) := s.filterMap readSide
def rep (n : Nat) (s : List α) : List (Name α) := List.replicate n mark ++ s.map side

variable {m n : Nat} {M : Menu α} {x y z : Term (Name α)}

theorem nonempty_rule (hm : 0 < m) (a : Name α) (s) (p : Declare M m a s) : s ≠ [] := by
  cases p
  · simp; omega
  · simp

theorem grade_append (m : Nat) (s t : List (Name α)) :
    grade m (s++t) = grade m s + grade m t := by
  simp [grade]

theorem side_append (s t : List (Name α)) :
    lettersOnly (s++t) = lettersOnly s ++ lettersOnly t := by simp [lettersOnly]

theorem rep_append (a b : Nat) (u v : List α) :
    Eqw (Declare M m) (rep a u ++ rep b v) (rep (a+b) (u++v)) := by
  have e := middle (S:=Declare M m) (List.replicate a mark) (u.map side)
    (List.replicate b mark) (v.map side)
  have p := copies_add [mark (α:=α)] a b
  simp only [copies_piece] at p
  simp only [rep,p,List.map_append]
  exact e

theorem marker_data (m n : Nat) :
    grade (α:=α) m (List.replicate n mark) = n ∧
    lettersOnly (α:=α) (List.replicate n mark) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [grade,lettersOnly,List.replicate_succ,List.map_cons,List.sum_cons,
      List.filterMap_cons,wt,readSide] at *
    exact ⟨by omega,ih.2⟩

theorem side_data (m : Nat) (s : List α) :
    grade m (s.map side) = 0 ∧ lettersOnly (s.map side) = s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih =>
    simp only [grade,lettersOnly,List.map_cons,List.sum_cons,List.filterMap_cons,wt,readSide] at *
    exact ⟨by omega,congrArg (a :: ·) ih.2⟩

theorem represent (m n : Nat) (s : List α) :
    grade m (rep n s) = n ∧ lettersOnly (rep n s) = s := by
  have i := marker_data (α:=α) m n
  have j := side_data m s
  rw [rep,grade_append,side_append,i.1,i.2,j.1,j.2]
  simp

theorem normalize (M : Menu α) (m : Nat) (s : List (Name α)) :
    Eqw (Declare M m) s (rep (grade m s) (lettersOnly s)) := by
  induction s with
  | nil => exact same _
  | cons a s ih =>
    have i : Eqw (Declare M m) [a] (rep (grade m [a]) (lettersOnly [a])) := by
      cases a
      · exact same _
      · exact same _
      · rw [show grade (α:=α) m [aux] = m by simp [grade,wt],rep]
        simp only [show lettersOnly (α:=α) [aux] = [] by rfl,List.map_nil,List.append_nil]
        exact .rule .markers
    change Eqw _ ([a]++s) (rep (grade m ([a]++s)) (lettersOnly ([a]++s)))
    rw [grade_append,side_append]
    exact (both i ih).chain (rep_append _ _ _ _)

theorem weight_pos (hm : 0 < m) (x : Term (Name α)) :
    0 < grade m (letters x) + (lettersOnly (letters x)).length := by
  induction x with
  | piece a =>
    cases a
    · exact Nat.zero_lt_one
    · exact Nat.zero_lt_one
    · change 0 < (m+0)+0; omega
  | add x y i j =>
    rw [letters,grade_append,side_append,List.length_append]
    omega

def expand (hm : 0 < m) (x : Term (Name α)) : Obj α :=
  ⟨grade m (letters x),lettersOnly (letters x),weight_pos hm x⟩

theorem expand_join (hm : 0 < m) (x y : Term (Name α)) :
    expand hm (.add x y) = plus (expand hm x) (expand hm y) := by
  simp only [expand,letters,grade_append,side_append,plus]

theorem represents (hm : 0 < m) (a : Obj α) : ∃ x, expand hm x = a := by
  obtain ⟨u,v⟩ := represent m a.level a.side
  have h : rep a.level a.side ≠ [] := by
    intro g
    rw [g,show grade (α:=α) m [] = 0 by rfl] at u
    rw [g,show lettersOnly (α:=α) [] = [] by rfl] at v
    have := a.nonempty
    rw [← u,← v,List.length_nil] at this
    omega
  obtain ⟨x,_,e⟩ := read_nonempty h
  refine ⟨x,?_⟩
  simp only [expand,e,u,v]

end Observations.Presentation
