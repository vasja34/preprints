import SplitArithmetic.Rank

/-! A full discovery tree keeps the actual names as vertices.
The sign witness for its latest pair is enough to constrain every
newly visible rule. No ordering of siblings enters the conclusion. -/
namespace SplitArithmetic.Discovery
open Finset
variable {ι : Type} [DecidableEq ι] {r : ι → ι × ι}
  {s f : Finset ι} {o i : ι}

inductive Tree (r : ι → ι × ι) (o : ι) : Finset ι → Finset ι → Prop where
  | root : Tree r o {o} ∅
  | fork {s f : Finset ι} {i : ι} : Tree r o s f → i ∈ s → i ∉ f →
      (r i).1 ∉ s → (r i).2 ∉ s → (r i).1 ≠ (r i).2 →
      Tree r o (addTwo s (r i).1 (r i).2) (insert i f)

def returns (r : ι → ι × ι) (o i : ι) :=
  ((r i).1 = i ∧ (r i).2 = o) ∨ ((r i).1 = o ∧ (r i).2 = i)

def returnTree [Fintype ι] (r : ι → ι × ι) :=
  ∃ o f, Tree r o univ f ∧ ∀ i ∉ f, returns r o i

def apart (r : ι → ι × ι) (s : Finset ι) :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ v, balanced r v → v x = v y) → x = y

def settled (r : ι → ι × ι) (o : ι) (s f : Finset ι) :=
  ∀ x ∈ s, (r x).1 ∈ s → (r x).2 ∈ s → x ∈ f ∨ returns r o x

theorem Tree.origin (t : Tree r o s f) : o ∈ s := by
  induction t with
  | root => simp
  | fork _ _ _ _ _ _ ih => simp [addTwo,ih]

theorem Tree.cardinality (t : Tree r o s f) : s.card = 2*f.card+1 := by
  induction t with
  | root => simp
  | fork _ _ a b c d ih =>
    rw [addTwo,card_insert_of_notMem (by simp [b,d]),card_insert_of_notMem c,
      card_insert_of_notMem a,ih]
    omega

theorem Tree.used (t : Tree r o s f) (h : i ∈ f) : (r i).1 ∈ s ∧ (r i).2 ∈ s := by
  induction t with
  | root => simp at h
  | fork _ _ _ _ _ _ ih =>
    rcases mem_insert.mp h with rfl|u
    · simp [addTwo]
    obtain ⟨a,b⟩ := ih u
    simp [addTwo,a,b]

omit [DecidableEq ι] in
theorem pair_values (u : i ∈ s) (g : gain r s (r i).1) :
    ∃ v, balanced r v ∧ (∀ j ∈ s, v j = 0) ∧ v (r i).1 = 1 ∧ v (r i).2 = -1 := by
  obtain ⟨w,e,z,a⟩ := tune g (v:=fun _ => 0) (by intro j; simp) 1
  exact ⟨w,e,z,a,by linarith [z i u,e i]⟩

theorem stay_apart (d : apart r s) (u : i ∈ s) (g : gain r s (r i).1) :
    apart r (addTwo s (r i).1 (r i).2) := by
  obtain ⟨v,p,z,a,b⟩ := pair_values u g
  intro x l y k e
  have h := e v p
  simp only [addTwo,mem_insert] at l k
  rcases l with rfl|rfl|m <;> rcases k with rfl|rfl|n
  · rfl
  · linarith
  · linarith [z _ n]
  · linarith
  · rfl
  · linarith [z _ n]
  · linarith [z _ m]
  · linarith [z _ m]
  exact d _ m _ n e

omit [DecidableEq ι] in
theorem loop {x : ι} (b : blank r o) (v : o ∈ s) (d : apart r s)
    (g : ((r x).1 = x ∧ (r x).2 ∈ s) ∨ ((r x).1 ∈ s ∧ (r x).2 = x)) :
    returns r o x := by
  rcases g with ⟨a,c⟩|⟨a,c⟩
  · exact Or.inl ⟨a,d _ c _ v (fun w h => by have t := h x;rw [a] at t;linarith [b w h])⟩
  exact Or.inr ⟨d _ a _ v (fun w h => by have t := h x;rw [c] at t;linarith [b w h]),c⟩

omit [DecidableEq ι] in
theorem new_rule {x y : ι} (b : blank r o) (v : o ∈ s) (d : apart r s)
    {w} (t : balanced r w) (z : ∀ j ∈ s, w j = 0) (a : w x ≠ 0) (c : w y = -w x)
    (l : (r x).1 = x ∨ (r x).1 = y ∨ (r x).1 ∈ s)
    (k : (r x).2 = x ∨ (r x).2 = y ∨ (r x).2 ∈ s) : returns r o x := by
  apply loop b v d
  have e := t x
  rcases l with m|m|m <;> rcases k with n|n|n
  · rw [m,n] at e;exact (a (by linarith)).elim
  · rw [m,n] at e;exact (a (by linarith)).elim
  · exact Or.inl ⟨m,n⟩
  · rw [m,n] at e;exact (a (by linarith)).elim
  · rw [m,n] at e;exact (a (by linarith)).elim
  · rw [m,z _ n] at e;exact (a (by linarith)).elim
  · exact Or.inr ⟨m,n⟩
  · rw [z _ m,n] at e;exact (a (by linarith)).elim
  rw [z _ m,z _ n] at e;exact (a (by linarith)).elim

end SplitArithmetic.Discovery
