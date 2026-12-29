import Splitting.Samples

/-! A decision procedure can see the two labelled answers after each query.
It can depend on its entire (most recent first) answer history. There is no
assumed bound on when it may stop. A true verdict means blindness. -/
namespace Splitting
open Term

abbrev Answers := List (Bool × Bool)
abbrev Policy := Answers → Bool ⊕ Trial

def replies (q : Term → Bool) (t : Trial) := (q (result a t), q (result b t))

inductive Stops (p : Policy) (q : Term → Bool) : Answers → Bool → Prop where
  | done {history verdict} : p history = .inl verdict → Stops p q history verdict
  | ask {history t verdict} : p history = .inr t →
      Stops p q (replies q t :: history) verdict → Stops p q history verdict

theorem off_path {p : Policy} {h : Answers} {v : Bool} (e : Stops p blank h v) :
    ∃ ts : List Trial, ∀ q : Term → Bool,
      (∀ t ∈ ts, q (result a t) = false ∧ q (result b t) = false) → Stops p q h v := by
  induction e with
  | done hp => exact ⟨[],fun _ _ => .done hp⟩
  | @ask history t verdict hp _ ih =>
    obtain ⟨ts,hs⟩ := ih
    refine ⟨t::ts,?_⟩
    intro q hq
    have ht := hq t (List.mem_cons_self)
    have eq : replies q t = replies blank t := Prod.ext ht.1 ht.2
    apply Stops.ask hp
    rw [eq]
    exact hs q (fun u hu => hq u (List.mem_cons_of_mem _ hu))

theorem adaptive_misses {p : Policy} {verdict : Bool} (e : Stops p blank [] verdict) :
    ∃ q : Term → Bool, Respects q ∧ ¬Blind q ∧ Stops p q [] verdict := by
  obtain ⟨ts,h⟩ := off_path e
  obtain ⟨q,hq,nq,ht⟩ := finite_misses ts
  exact ⟨q,hq,nq,h q ht⟩

theorem no_decider (p : Policy) :
    ¬ ((∃ v, Stops p blank [] v) ∧
      ∀ q : Term → Bool, Respects q → ∀ v, Stops p q [] v → (v = true ↔ Blind q)) := by
  rintro ⟨⟨v,hv⟩,sound⟩
  have pos := (sound blank one_answer.1 v hv).mpr blind_readers.1
  obtain ⟨q,hq,see,endq⟩ := adaptive_misses hv
  exact see ((sound q hq v endq).mp pos)

end Splitting
