import SplitArithmetic.Signs

/-! Each unspent dimension costs two names. Without an identically
zero root, a further unit of slack is necessary. -/
namespace SplitArithmetic.Discovery
open Finset
variable {ι : Type} [DecidableEq ι] [Fintype ι] {r : ι → ι × ι}
  {s : Finset ι} {i : ι}

noncomputable def spent (r : ι → ι × ι) (s : Finset ι) := 2*free r s+s.card

omit [Fintype ι] in
theorem rises (u : step r s i) (g : ¬gain r s (r i).1) :
    spent r (addTwo s (r i).1 (r i).2) = 2*free r s+(addTwo s (r i).1 (r i).2).card ∧
    spent r s < spent r (addTwo s (r i).1 (r i).2) := by
  have t := card_lt_card (grows u.2)
  unfold spent free
  rw [fixed_children u.1 g]
  omega

omit [Fintype ι] in
theorem next_seen (u : step r s i) : (addTwo s (r i).1 (r i).2).Nonempty :=
  ⟨i, (grows u.2).1 u.1⟩

theorem monotone (u : step r s i) :
    spent r s ≤ spent r (addTwo s (r i).1 (r i).2) := by
  by_cases g : gain r s (r i).1
  · unfold spent
    rw [two_new u.1 g]
    have := at_most_one (r:=r) u.1
    omega
  exact (rises u g).2.le

theorem budget (h : reaches r) (v : s.Nonempty) : spent r s ≤ Fintype.card ι := by
  induction s using strongDownwardInductionOn (n:=Fintype.card ι) with
  | H s ih _ =>
    by_cases p : s = univ
    · simp [p,spent,done]
    obtain ⟨i,u⟩ := discover h v p
    exact (monotone u).trans (ih (card_le_univ _) (grows u.2) (next_seen u))
  | _ => exact card_le_univ _

theorem last_gain (b : ∀ a, ¬ blank r a) (u : i ∈ s) (g : gain r s (r i).1) :
    addTwo s (r i).1 (r i).2 ≠ univ := by
  intro e
  obtain ⟨w,p,z,a⟩ := tune g (v:=fun _ => 0) (by intro j;simp) (-1)
  have l : w (r i).2 = 1 := by linarith [p i,z i u]
  obtain ⟨j,n,d⟩ := lone b p (show w (r i).1 < 0 by linarith)
  have m : j ∈ addTwo s (r i).1 (r i).2 := e.symm ▸ mem_univ _
  simp only [addTwo,mem_insert,n,false_or] at m
  rcases m with rfl|m
  · linarith
  exact d.ne (z j m)

theorem last_light (h : reaches r) (b : ∀ a, ¬ blank r a) (u : i ∈ s) (v : sunny r s) :
    addTwo s (r i).1 (r i).2 ≠ univ := by
  intro e
  obtain ⟨w,p,z,j,m,d⟩ := v
  apply dark h
  refine ⟨w,p,?_,j,mem_univ _,d⟩
  have neg (k : ι) (a : w k < 0) : k = (r i).1 ∨ k = (r i).2 := by
    have t : k ∈ addTwo s (r i).1 (r i).2 := e.symm ▸ mem_univ _
    simp only [addTwo,mem_insert] at t
    exact t.imp_right (fun x => x.resolve_right (fun y => a.not_ge (z k y)))
  intro k _
  by_contra! a
  obtain ⟨t,n,l⟩ := lone b p a
  have g := p i
  have f := z i u
  rcases neg k a with x|x <;> rcases neg t l with y|y <;> rw [x] at a <;> rw [y] at l
  · exact n (y.trans x.symm)
  · linarith
  · linarith
  exact n (y.trans x.symm)

theorem slack (h : reaches r) (b : ∀ a, ¬ blank r a) (v : s.Nonempty) (k : s ≠ univ) :
    spent r s < Fintype.card ι ∧
    (sunny r s → spent r s + 2 ≤ Fintype.card ι) ∧
    (peaks r s → spent r s + 3 ≤ Fintype.card ι) := by
  induction s using strongDownwardInductionOn (n:=Fintype.card ι) with
  | H s ih _ =>
    obtain ⟨i,u⟩ := discover h v k
    let t := addTwo s (r i).1 (r i).2
    have advance := ih (card_le_univ _) (grows u.2) (next_seen u)
    by_cases g : gain r s (r i).1
    · obtain ⟨x,y,z⟩ := advance (last_gain b u.1 g)
      have l := monotone u
      exact ⟨l.trans_lt x,fun p => (Nat.add_le_add_right l 2).trans (y (sunny_gain p u.1 g)),
        fun p => (Nat.add_le_add_right l 3).trans (z (peak_gain p u.1 g))⟩
    obtain ⟨m,n⟩ := rises u g
    refine ⟨n.trans_le (budget h (next_seen u)),fun p => ?_,fun p => ?_⟩
    · have := (advance (last_light h b u.1 p)).1
      omega
    have l := advance (last_light h b u.1 (daylight v p))
    by_cases f : t.card < s.card+2
    · have := l.2.1 (peak_one p u.1 f)
      omega
    have q := l.1
    change spent r _ = 2*free r s+t.card at m
    change 2*free r s+s.card+3 ≤ _
    omega
  | _ => exact card_le_univ _

end SplitArithmetic.Discovery
