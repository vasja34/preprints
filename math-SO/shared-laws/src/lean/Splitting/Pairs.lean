import Splitting.Finite
import Splitting.Separation

namespace Splitting
open Term

def PairOf (u v z : Term) : Prop := z = u ∨ z = v

def Adjacent (u v : Term) : Prop := v ≃ₛ u ◇ a ∨ v ≃ₛ u ◇ b

theorem near (u v : Term) :
    Adjacent u v ↔ (v ◇ mirror u) ≃ₛ a ∨ (v ◇ mirror u) ≃ₛ b := by
  have e (w : Term) : v ≃ₛ u ◇ w ↔ v ◇ mirror u ≃ₛ w := by
    constructor
    · intro h
      exact (Eqv.pair (h.trans (.swap _ _)) (.refl _)).trans (undo_common _ _)
    · intro h
      exact (difference v u).symm.trans (.pair (.refl _) h)
  exact or_congr (e a) (e b)

theorem generated_pair (u v d : Term) :
    Span (PairOf u v) u d ↔ ∃ p, act (v ◇ mirror u) p ≃ₛ d := by
  let t := v ◇ mirror u
  constructor
  · intro h
    induction h with
    | base => exact ⟨c,act_neutral _⟩
    | diff w hw =>
      rcases hw with rfl | rfl
      · exact ⟨c,(act_neutral _).trans (opposite _).symm⟩
      · exact ⟨a,by rw [act_mark]; exact .refl _⟩
    | transport _ e ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨p,hp.trans e⟩
    | combine _ _ ih jh =>
      obtain ⟨p,hp⟩ := ih
      obtain ⟨q,hq⟩ := jh
      exact ⟨p ◇ q,(join_data _ _ _).trans (.pair hp hq)⟩
    | reverse _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨mirror p,(must_reverse (lawful _) _).trans (mirror_congr hp)⟩
  · rintro ⟨p,hp⟩
    have g : Span (PairOf u v) u t := .diff v (.inr rfl)
    suffices h : Span (PairOf u v) u (act p t) from
      h.transport ((interchange p t).trans hp)
    clear hp
    induction p with
    | a => exact g
    | b => exact .reverse g
    | c => exact .base
    | join _ _ ih jh => exact .combine ih jh

def screen (u v x : Term) : Bool :=
  let d := v ◇ mirror u
  reachable (d ◇ d) (x ◇ mirror u)

theorem screen_exact (u v : Term) : Marks (PairOf u v) u (screen u v) := by
  intro x
  rw [screen, reachable_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨act (v ◇ mirror u) p,(generated_pair _ _ _).mpr ⟨p,.refl _⟩,?_⟩
    exact (difference x u).symm.trans (.pair (.refl u) h.symm)
  · rintro ⟨t,g,e⟩
    obtain ⟨p,hp⟩ := (generated_pair _ _ _).mp g
    exact ⟨p, (Eqv.pair hp hp).trans ((undo_common _ u).symm.trans
      (.pair ((Eqv.swap _ _).trans e.symm) (.refl _)))⟩

theorem pair_span (u v : Term) :
    Tells (PairOf u v) ↔ Span (PairOf u v) u a :=
  selection (screen_exact _ _) (.inl rfl)

theorem two_settings (u v : Term) : Tells (PairOf u v) ↔ Adjacent u v := by
  rw [pair_span,generated_pair,near]
  constructor
  · rintro ⟨p,h⟩
    exact ((build_mark _ _).mp h).imp And.left And.left
  · rintro (h|h)
    · exact ⟨a,(build_mark _ _).mpr (.inl ⟨h,.refl _⟩)⟩
    · exact ⟨b,(build_mark _ _).mpr (.inr ⟨h,.refl _⟩)⟩

theorem pair_witness {u v : Term} (bad : ¬ Adjacent u v) :
    Respects (screen u v) ∧ Like (screen u v) u ∧ Like (screen u v) v ∧
    screen u v (law a a a ◇ (u ◇ a)) = false ∧ screen u v (law b a a ◇ (u ◇ a)) = true := by
  have m := screen_exact u v
  exact ⟨indicator_object m, chosen m u (.inl rfl), chosen m v (.inr rfl),
    differs m (fun h => bad ((two_settings _ _).mp ((pair_span _ _).mpr h)))⟩

theorem one_never (u : Term) : ¬Tells (PairOf u u) := by
  rw [two_settings,near]
  rintro (h|h)
  · exact distinct_letters.2.2 (h.symm.trans (opposite u))
  · exact distinct_letters.2.2 (mirror_congr (h.symm.trans (opposite u)))

theorem neighbours : Tells (PairOf c a) :=
  (two_settings _ _).mpr (.inl (first_neutral _).symm)

theorem empty_fails : ¬Tells (fun _ => False) := by
  intro h
  have e := h lamp lamp_object (fun _ h => False.elim h) a a b
  exact Bool.noConfusion e

def two := a ◇ a
def five := two ◇ two ◇ a
def ThreeSides (z : Term) := z = c ∨ z = two ∨ z = five

theorem triple_settings :
    Tells ThreeSides ∧ ¬Tells (PairOf c two) ∧ ¬Tells (PairOf c five) ∧
      ¬Tells (PairOf two five) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq hs
    refine sufficient hq (u:=c) (s:=ThreeSides) (.inl rfl) ?_ hs
    have d : Span ThreeSides c two := Span.transport
      (.diff two (.inr (.inl rfl))) (neutral two)
    have f : Span ThreeSides c five := Span.transport
      (.diff five (.inr (.inr rfl))) (neutral five)
    exact (f.combine (d.combine d).reverse).transport
      ((Eqv.pair (.swap _ _) (.refl _)).trans (undo_common a (two ◇ two)))
  all_goals
    rw [two_settings]
    simp only [Adjacent, normal_iff]
    decide

end Splitting
