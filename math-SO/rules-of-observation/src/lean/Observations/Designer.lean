import Observations.Price

/-! Turn one successful row entry into an executable question. The input of
the designer is a named alternative, not a reading of the hidden assembly. -/
namespace Observations
variable {α : Type} [DecidableEq α] {M : Menu α} {m t k : Nat}
variable {x y : Obj α} {q : Query α}

def mate (P : Menu α) (a : α) :=
  ((P.packets.find? (fun p => decide (a ∈ p))).getD []).erase a

def inverseWord (P : Menu α) (w : List α) := w.flatMap (mate P)

theorem mate_ok (P : Menu α) (a : α) : Home P (a :: mate P a) := by
  unfold mate
  cases e : P.packets.find? (fun p => decide (a ∈ p)) with
  | none =>
    obtain ⟨p,h,g⟩ := P.cover a
    exact False.elim (List.find?_eq_none.mp e p h (decide_eq_true g))
  | some p =>
    have l := List.find?_some e
    have h : a ∈ p := of_decide_eq_true l
    exact (State.order (List.perm_cons_erase h).symm).chain
      (.packet (List.mem_of_find?_eq_some e))

theorem inverse_ok (P : Menu α) (u : List α) : Home P (u ++ inverseWord P u) := by
  induction u with
  | nil => exact same_word _
  | cons a u ih =>
    have f := together (mate_ok P a) ih
    have g := State.order (P:=P) (List.Perm.cons a (List.perm_append_comm
      (l₁:=u) (l₂:=mate P a)))
    rw [← List.append_assoc] at f
    simpa only [Home,inverseWord,List.flatMap_cons,List.append_assoc,List.cons_append,
      List.nil_append] using (g.extra (inverseWord P u)).chain f

def design (P : Menu α) (m k t : Nat) (x : Obj α) : Option (Query α) :=
  (search m t x.level k).map (fun tr => .move 0 (inverseWord P x.side) (compile tr))

theorem design_result (hm : 0 < m) (hx : m ≤ x.level) (e : design M m k t x = some q) :
    Allowed AnySide k t q ∧
      ∀ z : Obj α, z.level = x.level → (Yes M m q z ↔ State M x.side z.side) := by
  obtain ⟨tr,h,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨g,b⟩ := query_bound hm hx h M (inverseWord M x.side)
  exact ⟨g,fun z f => (b z f).trans (home_test (inverse_ok M x.side))⟩

theorem design_decides (hm : 0 < m) (hx : m ≤ x.level) (e : x.level = y.level)
    (u : ¬State M x.side y.side) :
    Separates M m AnySide k t x y ↔ design M m k t x ≠ none := by
  rw [decide_price hm hx e u,design]
  simp

end Observations
