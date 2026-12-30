import Observations.Records

/-! Independent total questions. A default is used to construct one
completion, never to infer an unrecorded answer. -/
namespace Observations.Deduction
variable {α β ι : Type} {S : α → Term α → Prop} {L : Term α → β → Prop}
variable {x y z : Term α} {a b : β} {f : Term α → β}

def Pins (S : α → Term α → Prop) (L : Term α → β → Prop) (x : Term α) (a : β) :=
  ∃ u, Derive S x u ∧ L u a

def Consistent (S : α → Term α → Prop) (L : Term α → β → Prop) :=
  ∀ {x y a b}, Derive S x y → L x a → L y b → a = b

def Completes (S : α → Term α → Prop) (L : Term α → β → Prop) (f : Term α → β) :=
  (∀ {x y}, Derive S x y → f x = f y) ∧ ∀ {x a}, L x a → f x = a

theorem read_pin (h : Completes S L f) (p : Pins S L x a) : f x = a := by
  obtain ⟨_,e,l⟩ := p
  exact (h.1 e).trans (h.2 l)

theorem pin_unique (c : Consistent S L) (p : Pins S L x a) (r : Pins S L x b) : a = b := by
  obtain ⟨u,h,g⟩ := p
  obtain ⟨v,e,l⟩ := r
  exact c (.chain (.back h) e) g l

theorem pin_transfer (h : Derive S x y) (p : Pins S L y a) : Pins S L x a := by
  obtain ⟨z,d,g⟩ := p
  exact ⟨z,.chain h d,g⟩

theorem completion (defaultValue : β) : (∃ f, Completes S L f) ↔ Consistent S L := by
  constructor
  · rintro ⟨f,r,p⟩ x y a b h l g
    exact (p l).symm.trans ((r h).trans (p g))
  intro c
  classical
  let choose (x : Term α) :=
    if h : ∃ a, Pins S L x a then Classical.choose h else defaultValue
  have keeps {x a} (e : Pins S L x a) : choose x = a := by
    have p : ∃ a, Pins S L x a := ⟨a,e⟩
    unfold choose
    rw [dite_eq_left p]
    exact pin_unique c (Classical.choose_spec p) e
  refine ⟨choose,?_,fun {x a} l => keeps ⟨x,.same x,l⟩⟩
  intro x y h
  by_cases t : ∃ a, Pins S L y a
  · obtain ⟨a,d⟩ := t
    exact (keeps (pin_transfer h d)).trans (keeps d).symm
  have n : ¬∃ a, Pins S L x a := by
    rintro ⟨a,g⟩
    exact t ⟨a,pin_transfer (.back h) g⟩
  simp only [choose,dite_eq_right t,dite_eq_right n]

theorem assign_free (h : Completes S L f) (free : ¬∃ a, Pins S L x a)
    (distinct : ¬Derive S x y) (a : β) :
    ∃ g, Completes S L g ∧ g x = a ∧ g y = f y := by
  classical
  let g (u : Term α) := if Derive S x u then a else f u
  refine ⟨g,⟨?_,?_⟩,ite_eq_left (.same _),ite_eq_right distinct⟩
  · intro u v d
    have e : Derive S x u ↔ Derive S x v := ⟨fun r => .chain r d,fun r => .chain r (.back d)⟩
    simp only [g,e,h.1 d]
  intro u b l
  have r : ¬Derive S x u := fun e => free ⟨b,u,e,l⟩
  simp only [g,ite_eq_right r,h.2 l]

theorem forced_equal (c : Consistent S L) (defaultValue : β) :
    (∀ f, Completes S L f → f x = f y) ↔
      Derive S x y ∨ (∀ a b : β, a = b) ∨ ∃ a, Pins S L x a ∧ Pins S L y a := by
  constructor
  · intro h
    by_cases d : Derive S x y
    · exact .inl d
    obtain ⟨f,l⟩ := (completion defaultValue).mpr c
    have collapse (i j : Term α) (s : ¬Derive S i j)
        (r : ∀ f, Completes S L f → f i = f j) (e : ¬∃ a, Pins S L i a) : ∀ a b : β, a = b := by
      have all (a : β) : a = f j := by
        obtain ⟨g,t,u,v⟩ := assign_free l e s a
        exact u.symm.trans ((r g t).trans v)
      exact fun a b => (all a).trans (all b).symm
    by_cases p : ∃ a, Pins S L x a
    · by_cases q : ∃ b, Pins S L y b
      · obtain ⟨a,p⟩ := p
        obtain ⟨b,q⟩ := q
        have z := (read_pin l p).symm.trans ((h f l).trans (read_pin l q))
        exact .inr (.inr ⟨a,p,z.symm ▸ q⟩)
      exact .inr (.inl (collapse y x (fun s => d (.back s)) (fun g t => (h g t).symm) q))
    exact .inr (.inl (collapse x y d h p))
  rintro (d|a|⟨u,p,q⟩) f h
  · exact h.1 d
  · exact a _ _
  exact (read_pin h p).trans (read_pin h q).symm

theorem forced_different (c : Consistent S L) (defaultValue : β) :
    (∀ f, Completes S L f → f x ≠ f y) ↔
      ∃ a b, Pins S L x a ∧ Pins S L y b ∧ a ≠ b := by
  constructor
  · intro h
    obtain ⟨f,l⟩ := (completion defaultValue).mpr c
    have d : ¬Derive S x y := fun e => h f l (l.1 e)
    have both (i j : Term α) (s : ¬Derive S i j)
        (r : ∀ f, Completes S L f → f i ≠ f j) : ∃ a, Pins S L i a := by
      apply Classical.byContradiction
      intro e
      obtain ⟨g,t,u,v⟩ := assign_free l e s (f j)
      exact r g t (u.trans v.symm)
    obtain ⟨a,p⟩ := both x y d h
    obtain ⟨b,q⟩ := both y x (fun s => d (.back s)) (fun g t => Ne.symm (h g t))
    exact ⟨a,b,p,q,fun e => h f l ((read_pin l p).trans (e.trans (read_pin l q).symm))⟩
  rintro ⟨a,b,p,q,d⟩ f h e
  exact d ((read_pin h p).symm.trans (e.trans (read_pin h q)))

theorem independent {B : ι → Type} (L : (i : ι) → Term α → B i → Prop)
    (d : ∀ i, B i) :
    (∃ f : (i : ι) → Term α → B i, ∀ i, Completes S (L i) (f i)) ↔
      ∀ i, Consistent S (L i) := by
  constructor
  · rintro ⟨f,h⟩ i
    exact (completion (d i)).mp ⟨_,h i⟩
  intro c
  exact Classical.axiomOfChoice (fun i => (completion (d i)).mpr (c i))

end Observations.Deduction
