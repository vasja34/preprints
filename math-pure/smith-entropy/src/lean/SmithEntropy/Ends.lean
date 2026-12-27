module

public import SmithEntropy.Overlap

@[expose] public section
noncomputable section

/-! At the start the difference can be prescribed exactly on rows with at least one filled axis. -/

namespace SmithEntropy

open AddSubgroup Function SmithEntropy.Flag Index
variable {I J G : Type} [AddCommGroup G]
variable {R : Type} [DecidableEq R] {n : ℕ}
variable (u w : R → Prop) (v : Matrix R (Fin n) ℤ)
open scoped Classical

def filled (u w : R → Prop) : R → Prop := fun j => u j ∨ w j

def count {T : Type} [Fintype T] (a : T → Prop) :=
  ∑ j, if a j then 1 else (0 : ℕ)

variable [Fintype R]

theorem count_eq {T : Type} [Fintype T] (a : T → Prop) :
    count a = Nat.card {j // a j} := by
  rw [count, Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter]
  simp

omit [DecidableEq R] in
theorem count_compl (a : R → Prop) : count a + count (fun j => ¬a j) = Fintype.card R := by
  rw [count,count,←Finset.sum_add_distrib]
  trans ∑ _ : R, (1 : ℕ)
  · apply Finset.sum_congr rfl
    intro j _; by_cases h : a j <;> simp [h]
  · simp

namespace Gluing

variable (g : Gluing I J G)

def start := (ambientFlag u w v I J 0).map (g.rows R)

theorem start_vanish (a : g.start u w v) (j : R) (h : ¬filled u w j) : a.val j = 0 := by
  obtain ⟨x,hx,e⟩ := a.property
  obtain ⟨l,r⟩ := (mem_ambient ..).mp hx
  have z : readRow x j = 0 :=
    Prod.ext (funext fun s => (initial u v).mp (l s) j (fun b => h (.inl b)))
      (funext fun t => (initial w v).mp (r t) j (fun b => h (.inr b)))
  rw [← e]
  change g.difference (readRow x j) = 0
  rw [z, map_zero]

theorem start_onto (y : {j // filled u w j} → G) :
    ∃ a : g.start u w v, ∀ j : {j // filled u w j}, a.val j.val = y j := by
  have e (j : R) : ∃ x : Ambient I J,
      (¬u j → x.1 = 0) ∧ (¬w j → x.2 = 0) ∧
      ∀ h : filled u w j, g.difference x = y ⟨j,h⟩ := by
    by_cases l : u j
    · obtain ⟨b,r⟩ := g.ontoL (y ⟨j,.inl l⟩)
      exact ⟨(b,0),by simp [l,difference,r]⟩
    by_cases r : w j
    · obtain ⟨b,k⟩ := g.ontoR (-y ⟨j,.inr r⟩)
      exact ⟨(0,b),by simp [r,difference,k]⟩
    exact ⟨(0,0), fun _ => rfl,fun _ => rfl,fun h => (h.elim l r).elim⟩
  choose x hx using e
  let a : ArraySpace I J R := (fun i j => (x j).1 i,fun i j => (x j).2 i)
  have h : a ∈ ambientFlag u w v I J 0 := by
    rw [mem_ambient]
    exact ⟨fun s => (initial u v).mpr (fun j k => congrFun ((hx j).1 k) s),
      fun t => (initial w v).mpr (fun j k => congrFun ((hx j).2.1 k) t)⟩
  exact ⟨⟨_,a,h,rfl⟩,fun j => (hx j.val).2.2 j.property⟩

theorem first_change :
    g.change u w v 0 = Nat.card G ^ count (filled u w) := by
  let f : g.start u w v → ({j // filled u w j} → G) := fun a j => a.val j.val
  have fi : Injective f := by
    intro a b h
    refine Subtype.ext (funext fun j => ?_)
    by_cases k : filled u w j
    · exact congrFun h ⟨j,k⟩
    · rw [g.start_vanish u w v a j k,g.start_vanish u w v b j k]
  have fs : Surjective f := by
    intro y
    obtain ⟨a,e⟩ := g.start_onto u w v y
    exact ⟨a,funext e⟩
  rw [change,integral,relIndex_ker,count_eq, ← Nat.card_fun]
  exact Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)

theorem last_change (h : Full u w v) :
    g.change u w v n = Nat.card G ^ Fintype.card R := by
  have e : ambientFlag u w v I J n = ⊤ := by
    ext a; rw [mem_ambient,at_end _ _ h.1,at_end _ _ h.2];simp
  rw [change,e,relIndex_top_right,g.global_index]

end Gluing
end SmithEntropy
