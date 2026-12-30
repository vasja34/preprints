import SplitArithmetic.Chains

/-! A connected chain construction. From an interior vertex one may
finish its chain. From a head one visits every letter. -/
namespace SplitArithmetic.Build.Plan
open Finset
variable {Q R : Type} [DecidableEq Q] [DecidableEq R] {h : ℕ} (P : Plan Q R h)
  {S : P.Names → Prop}

def closed (S : P.Names → Prop) :=
  ∀ i, S i → ∀ j ∈ P.children i, S j

theorem follow (g : P.closed S) (j : Option Q) (k : ℕ) (v : k < (P.word j).length)
    (x : S (P.path j k)) : S (P.path j (k+1)) ∧
      ∀ i ∈ (P.word j)[k].val, S (P.letter i) := by
  rw [path,dite_eq_left v] at x
  constructor
  · exact g _ x _ (mem_insert_self _ _)
  intro i w
  exact g _ x _ (mem_insert_of_mem (mem_image_of_mem _ w))

theorem walk (g : P.closed S) (j : Option Q) {k : ℕ} (x : S (P.path j k)) (l : ℕ)
    (a : k ≤ l) (b : l ≤ (P.word j).length) : S (P.path j l) := by
  induction l, a using Nat.le_induction with
  | base => exact x
  | succ l _ ih => exact (P.follow g j l b (ih (by omega))).1

theorem head (g : P.closed S) (j : Option Q) (x : S (P.path j 0)) :
    ∀ i, S (P.letter i) := by
  intro i
  obtain ⟨r,y,u⟩ := P.covers j i
  obtain ⟨k,a,rfl⟩ := List.mem_iff_getElem.mp y
  exact (P.follow g j k a (P.walk g j x k (Nat.zero_le _) a.le)).2 i u

theorem strand (g : P.closed S) {x : R} (u : S (P.back x)) : S (P.path none 0) :=
  g _ u _ (mem_insert_of_mem (mem_insert_self _ _))

theorem start (g : P.closed S) {i : Q} (u : S (P.letter i)) : S (P.path (some i) 0) :=
  g _ u _ (mem_insert_of_mem (mem_insert_self _ _))

theorem all_letters (g : P.closed S) (v : ∃ x, S x) : ∀ i, S (P.letter i) := by
  obtain ⟨i,w⟩ := v
  rcases i with i|(x|⟨j,k⟩)
  · exact P.head g _ (P.start g w)
  · exact P.head g _ (P.strand g w)
  have t : S (P.path j k.val) := by rw [path,dite_eq_left k.isLt];exact w
  have e := P.walk g j t _ k.isLt.le le_rfl
  rw [path_stop] at e
  exact P.head g _ (P.strand g e)

variable [Nonempty Q]

theorem connected : Joined P.matrix := by
  intro S v e
  have g : P.closed S := by
    intro i x j w
    exact e j i x (by rw [P.column_at,ite_eq_left w];decide)
  have l := P.all_letters g v
  have a (j : Option Q) : S (P.path j 0) := by
    cases j with
    | some i => exact P.start g (l i)
    | none =>
      obtain ⟨i⟩ := ‹Nonempty Q›
      have k := P.walk g (some i) (P.start g (l i)) _ (Nat.zero_le _) le_rfl
      rw [path_stop] at k
      exact P.strand g k
  rintro (i|(x|⟨j,k⟩))
  · exact l i
  · obtain ⟨j,rfl⟩ := P.onto x
    change S (P.back (P.target j))
    rw [← path_stop]
    exact P.walk g j (a j) _ (Nat.zero_le _) le_rfl
  have u := P.walk g j (a j) _ (Nat.zero_le _) k.isLt.le
  rw [path,dite_eq_left k.isLt] at u
  exact u

variable [Fintype Q] [Fintype R]

theorem legal : Arity h P.matrix ∧ Distinct P.matrix := by
  refine ⟨⟨?_,?_,P.connected⟩,?_⟩
  · intro i j
    rw [P.column_at]
    split <;> decide
  · intro j
    change size (block (P.children j)) = _
    rw [length_block,P.count,Nat.cast_add,Nat.cast_one]
  intro i j
  rw [P.column_at]
  split <;> decide

end SplitArithmetic.Build.Plan
