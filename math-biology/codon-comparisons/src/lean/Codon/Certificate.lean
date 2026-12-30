import Mathlib.Data.Fintype.Card

namespace Codon
variable {X : Type} (p e : X → X → Prop)

/-- sec:object|All equivalences reproducing each recorded comparison -/
def Fits (r : X → X → Prop) :=
  Equivalence r ∧ ∀ a b, e a b → (r a b ↔ p a b)

/-- sec:object|Exact recovery against arbitrary equivalences -/
def Exact := ∀ r, Fits p e r → ∀ a b, r a b ↔ p a b

/-- thm:criterion|Every predicate respecting observed equalities is uniform within each class -/
def Linked := ∀ h : X → Prop,
  (∀ a b, e a b → p a b → (h a ↔ h b)) → ∀ a b, p a b → (h a ↔ h b)

/-- thm:criterion|Both possible orders of an observed separation between two classes -/
def Apart := ∀ a b, ¬p a b →
  ∃ x y, e x y ∧ ((p x a ∧ p y b) ∨ (p x b ∧ p y a))

/-- thm:criterion|A missed cut gives an admissible refinement -/
theorem split_refines (hp : Equivalence p) (h : X → Prop)
    (s : ∀ x y, e x y → p x y → (h x ↔ h y)) :
    Fits p e (fun x y => p x y ∧ (h x ↔ h y)) := by
  refine ⟨⟨fun a => ⟨hp.refl a, Iff.rfl⟩, fun t => ⟨hp.symm t.1, t.2.symm⟩,
    fun u v => ⟨hp.trans u.1 v.1, u.2.trans v.2⟩⟩, ?_⟩
  exact fun x y hxy => ⟨And.left, fun t => ⟨t, s x y hxy t⟩⟩

/-- thm:criterion|Identify the two blocks containing the chosen representatives -/
def Fuse (a b x y : X) := p x y ∨ (p x a ∧ p y b) ∨ (p x b ∧ p y a)

/-- thm:criterion|Merging the two blocks yields another equivalence -/
theorem fusion (hp : Equivalence p) (a b : X) : Equivalence (Fuse p a b) := by
  refine ⟨fun x => Or.inl (hp.refl x), ?_, ?_⟩
  · intro x y h
    rcases h with d | ⟨s,t⟩ | ⟨s,t⟩
    · exact Or.inl (hp.symm d)
    · exact Or.inr (Or.inr ⟨t,s⟩)
    · exact Or.inr (Or.inl ⟨t,s⟩)
  · intro x y z h k
    rcases h with d | ⟨s,t⟩ | ⟨s,t⟩ <;> rcases k with f | ⟨u,v⟩ | ⟨u,v⟩
    · exact Or.inl (hp.trans d f)
    · exact Or.inr (Or.inl ⟨hp.trans d u,v⟩)
    · exact Or.inr (Or.inr ⟨hp.trans d u,v⟩)
    · exact Or.inr (Or.inl ⟨s,hp.trans (hp.symm f) t⟩)
    · exact Or.inl (hp.trans (hp.trans s (hp.symm u)) (hp.trans t (hp.symm v)))
    · exact Or.inl (hp.trans s (hp.symm v))
    · exact Or.inr (Or.inr ⟨s,hp.trans (hp.symm f) t⟩)
    · exact Or.inl (hp.trans s (hp.symm v))
    · exact Or.inl (hp.trans (hp.trans s (hp.symm u)) (hp.trans t (hp.symm v)))

/-- thm:criterion|A certificate is exact precisely when it hits all cuts and all pairs of classes -/
theorem certificate (hp : Equivalence p) : Exact p e ↔ Linked p e ∧ Apart p e := by
  constructor
  · intro ex
    constructor
    · intro h s a b t
      exact ((ex _ (split_refines p e hp h s) a b).mpr t).2
    · intro a b d
      by_contra no
      have ok : Fits p e (Fuse p a b) := by
        refine ⟨fusion p hp a b, ?_⟩
        intro x y obs
        exact ⟨fun t => t.resolve_right (fun j => no ⟨x,y,obs,j⟩),Or.inl⟩
      exact d ((ex _ ok a b).mp (Or.inr (Or.inl ⟨hp.refl a,hp.refl b⟩)))
  · rintro ⟨links,apart⟩ r ⟨hr,agree⟩
    have keep (a b : X) (ab : p a b) : r a b := by
      refine (links (r a) ?_ a b ab).mp (hr.refl a)
      intro x y obs same
      have h := (agree x y obs).mpr same
      exact ⟨fun k => hr.trans k h,fun k => hr.trans k (hr.symm h)⟩
    intro a b
    refine ⟨?_,keep a b⟩
    intro rab
    by_contra d
    obtain ⟨x,y,o,h⟩ := apart a b d
    rcases h with ⟨s,t⟩ | ⟨s,t⟩
    · have u := (agree x y o).mp (hr.trans (hr.trans (keep _ _ s) rab) (hr.symm (keep _ _ t)))
      exact d (hp.trans (hp.symm s) (hp.trans u t))
    · have u := (agree x y o).mp (hr.trans (hr.trans (keep _ _ s) (hr.symm rab)) (hr.symm (keep _ _ t)))
      exact d (hp.trans (hp.symm t) (hp.trans (hp.symm u) s))

end Codon
