import SplitArithmetic.Reach

/-! Eliminating a chain means reading the suffix of its word, including
the final returning name. Terminal equations consume the entire word. -/
namespace SplitArithmetic.Build.Plan
open Finset
variable {Q R A : Type} [DecidableEq Q] [DecidableEq R] {h : ℕ} (P : Plan Q R h)
  [Fintype Q] [AddCommGroup A]

abbrev Reading (A : Type) [AddCommGroup A] := Col P.Names →ₗ[ℤ] A

def readQ (f : P.Reading A) := weights (fun i => f (piece (P.letter i)))
def readR (f : P.Reading A) (x : R) := f (piece (P.back x))

def obeys (f : P.Reading A) :=
  ∀ i, f (piece i) = f (block (P.children i))

def total (j : Option Q) := block (P.extra j) + pile (P.word j)

def suffix (f : P.Reading A) (j : Option Q) (k : ℕ) :=
  P.readR f (P.target j) + P.readQ f (pile ((P.word j).drop k))

def closed_form (f : P.Reading A) :=
  (∀ j k, f (piece (P.path j k)) = P.suffix f j k) ∧
  (∀ j, P.readR f (P.target j)+P.readQ f (P.total j) = 0)

variable {P} {f : P.Reading A}

omit [Fintype Q] in
theorem block_insert {i : P.Names} {s : Finset P.Names} (e : i ∉ s) :
    block (insert i s) = piece i + block s := sum_insert e

theorem read_block (f : P.Reading A) (s : Finset Q) :
    f (block (s.image P.letter)) = P.readQ f (block s) := by
  rw [block,block,map_sum,map_sum,sum_image P.inject.injOn]
  exact sum_congr rfl fun _ _ => by rw [readQ,weights_single]

theorem branch_values (f : P.Reading A) (j : Option Q) (k : ℕ) (s : Finset Q) :
    f (block (P.branch j k s)) = f (piece (P.path j k)) + P.readQ f (block s) := by
  rw [branch,block_insert (P.branch_sep _ _ _),map_add,read_block]

theorem step_value (g : P.obeys f) (j : Option Q) (k : ℕ) (v : k < (P.word j).length) :
    f (piece (P.path j k)) =
      f (piece (P.path j (k+1))) + P.readQ f (block (P.word j)[k].val) := by
  rw [path,dite_eq_left v,g (P.node j ⟨k,v⟩),node,children,branch_values]
  rfl

theorem suffix_step (f : P.Reading A) (j : Option Q) (k : ℕ) (v : k < (P.word j).length) :
    P.suffix f j k = P.suffix f j (k+1)+ P.readQ f (block (P.word j)[k].val) := by
  rw [suffix,suffix,List.drop_eq_getElem_cons v,pile_cons,map_add]
  abel

theorem suffix_rule (g : P.obeys f) (j : Option Q) (k : ℕ) :
    f (piece (P.path j k)) = P.suffix f j k := by
  have last (m : ℕ) (u : (P.word j).length ≤ m) :
      f (piece (P.path j m)) = P.suffix f j m := by
    rw [path,dite_eq_right (not_lt.mpr u),suffix,List.drop_eq_nil_of_le u]
    simp [pile,readR]
  rcases le_total k (P.word j).length with e|e
  · induction e using Nat.decreasingInduction with
    | self => exact last _ le_rfl
    | of_succ k v ih => rw [step_value g j k v,ih,suffix_step f j k v]
  exact last _ e

theorem head_value (f : P.Reading A) {j : Option Q}
    (g : f (piece (P.path j 0)) = P.suffix f j 0) :
    f (block (P.branch j 0 (P.extra j))) =
      P.readR f (P.target j)+P.readQ f (P.total j) := by
  rw [branch_values,g,suffix,List.drop_zero,total,map_add]
  abel

variable [Nonempty Q] [Nonempty R]

theorem eliminate (g : P.obeys f) : P.closed_form f := by
  refine ⟨suffix_rule g,fun j => ?_⟩
  rw [← head_value f (suffix_rule g j 0)]
  cases j with
  | some i =>
    have e := g (P.letter i)
    rw [letter,children,block_insert (P.letter_sep _),map_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | none =>
    obtain ⟨x⟩ := ‹Nonempty R›
    have e := g (P.back x)
    rw [back,children,block_insert (P.back_sep _),map_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)

omit [Nonempty R] in
theorem assemble (g : P.closed_form f) : P.obeys f := by
  have z (j : Option Q) : f (block (P.branch j 0 (P.extra j))) = 0 :=
    (head_value f (g.1 j 0)).trans (g.2 j)
  rintro (i|(x|⟨j,k⟩))
  · rw [children,block_insert (P.letter_sep _),map_add,z,add_zero];rfl
  · rw [children,block_insert (P.back_sep _),map_add,z,add_zero];rfl
  rw [children,branch_values,g.1]
  change f (piece (P.node j k)) = _
  have e := g.1 j k.val
  rw [path,dite_eq_left k.isLt,suffix_step f j k.val k.isLt] at e
  exact e

end SplitArithmetic.Build.Plan
