import SplitArithmetic.Return

/-! When an old parent sees the latest two children it must be their
discoverer. A newly seen parent can only return with the zero root. -/
namespace SplitArithmetic.Discovery
open Finset
variable {ι : Type} [DecidableEq ι] {r : ι → ι × ι} {s f : Finset ι} {o i : ι}

theorem stay_settled (b : blank r o) (v : o ∈ s) (d : apart r s) (p : settled r o s f)
    (u : i ∈ s) (g : gain r s (r i).1) :
    settled r o (addTwo s (r i).1 (r i).2) (insert i f) := by
  obtain ⟨w,t,z,a,c⟩ := pair_values u g
  intro x h l k
  simp only [addTwo,mem_insert] at h l k
  rcases h with rfl|rfl|m
  · right
    exact new_rule b v d t z (by linarith) (by linarith) l k
  · right
    exact new_rule b v d t z (by linarith) (by linarith) (or_left_comm.mp l) (or_left_comm.mp k)
  have e := t x
  rw [z _ m] at e
  rcases l with j|j|j <;> rcases k with n|n|n
  · rw [j,n] at e;linarith
  · left
    apply mem_insert.mpr
    exact Or.inl (d _ m _ u (fun w h => by rw [h x,j,n,← h i]))
  · rw [j,z _ n] at e;linarith
  · left
    apply mem_insert.mpr
    exact Or.inl (d _ m _ u (fun w h => by rw [h x,j,n,add_comm,← h i]))
  · rw [j,n] at e;linarith
  · rw [j,z _ n] at e;linarith
  · rw [z _ j,n] at e;linarith
  · rw [z _ j,n] at e;linarith
  exact (p x m j n).imp_left (fun y => mem_insert_of_mem y)

variable [Fintype ι]

theorem complete_tree (h : reaches r) (b : blank r o) (t : Tree r o s f)
    (d : apart r s) (p : settled r o s f) (m : spent r s = Fintype.card ι) :
    returnTree r := by
  induction s using strongDownwardInductionOn (n:=Fintype.card ι) generalizing f with
  | H s ih _ =>
    by_cases e : s = univ
    · subst s
      exact ⟨o,f,t,fun x n => (p x (mem_univ _) (mem_univ _) (mem_univ _)).resolve_left n⟩
    obtain ⟨i,u⟩ := discover h ⟨o,t.origin⟩ e
    have eq := le_antisymm (budget h (next_seen u)) (m ▸ monotone u :
      Fintype.card ι ≤ spent r (addTwo s (r i).1 (r i).2))
    have g : gain r s (r i).1 := by
      by_contra no
      have w := (rises u no).2
      omega
    obtain ⟨l,k,a⟩ := fresh u.1 g
    have n : i ∉ f := fun y => l (t.used y).1
    exact ih (card_le_univ _) (grows u.2) (Tree.fork t u.1 n l k a)
      (stay_apart d u.1 g) (stay_settled b t.origin d p u.1 g) eq
  | _ => exact card_le_univ _

theorem equality_tree [Nonempty ι] (h : reaches r) (e : 2*free r ∅+1 = Fintype.card ι) :
    returnTree r := by
  obtain ⟨o,b⟩ := needs_root h e
  refine complete_tree h b Tree.root ?_ ?_ ((zero_start b).trans e)
  · intro x l y k _
    exact (mem_singleton.mp l).trans (mem_singleton.mp k).symm
  intro x l u v
  right
  rw [mem_singleton.mp l] at u v ⊢
  exact Or.inl ⟨mem_singleton.mp u,mem_singleton.mp v⟩

end SplitArithmetic.Discovery
