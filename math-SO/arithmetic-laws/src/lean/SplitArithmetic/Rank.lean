import SplitArithmetic.Budget

/-! Start discovery at a zero type if possible. -/
namespace SplitArithmetic.Discovery
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r : ι → ι × ι}

theorem no_blank (h : reaches r) (b : ∀ a, ¬ blank r a) (a : ι) :
    2*free r ∅+2 ≤ Fintype.card ι := by
  have g : gain r ∅ a := by
    unfold blank at b
    obtain ⟨v,p,q⟩ := not_forall.mp (b a) |>.imp (fun _ t => not_imp.mp t)
    exact ⟨v,⟨p,by simp⟩,q⟩
  obtain ⟨w,p,_,e⟩ := tune g (v:=fun _ => 0) (by intro j; simp) 1
  have k : peaks r {a} := by
    intro i v
    rw [mem_singleton] at v
    exact ⟨w,p,by simp [e],by rw [v,e]⟩
  have s := singleton_nonempty a
  have t : ({a}:Finset ι) ≠ univ := fun eq => dark h (eq ▸ daylight s k)
  have u := (slack h b s t).2.2 k
  have v : free r ∅ ≤ free r {a}+1 :=
    one_condition (a:=a) (fun _ l m => ⟨l.1,by simpa using m⟩)
  rw [spent,card_singleton] at u
  omega

omit [DecidableEq ι] [Fintype ι] in
theorem zero_start {a : ι} (b : blank r a) : spent r {a} = 2*free r ∅+1 := by
  have eq : silent r {a} = silent r ∅ := by
    ext f
    exact ⟨fun e => ⟨e.1,by simp⟩, fun e => ⟨e.1, by simpa using b f e.1⟩⟩
  rw [spent,card_singleton,free,eq]
  rfl

variable [Nonempty ι]

theorem rank_cost (h : reaches r) : 2*free r ∅+1 ≤ Fintype.card ι := by
  by_cases n : ∃ a, blank r a
  · obtain ⟨a,t⟩ := n
    rw [← zero_start t]
    exact budget h (singleton_nonempty a)
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact (Nat.le_succ _).trans (no_blank h (not_exists.mp n) a)

theorem needs_root (h : reaches r) (q : 2*free r ∅+1 = Fintype.card ι) :
    ∃ a, blank r a := by
  by_contra! b
  obtain ⟨a⟩ := ‹Nonempty ι›
  have := no_blank h b a
  omega

end SplitArithmetic.Discovery
