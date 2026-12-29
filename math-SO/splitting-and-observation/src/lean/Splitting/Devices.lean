import Splitting.Products

/-! The device operations use only terms and structural equality. -/
namespace Splitting
open Term

def EquivalentMaps (f g : Term → Term) : Prop := ∀ x, f x ≃ₛ g x

def adjoinMaps (f g : Term → Term) (x : Term) := f x ◇ g x

def reverseMap (f : Term → Term) (x : Term) := mirror (f x)

theorem compatible {f g h k : Term → Term} (hf : AddMap f)
    (e : EquivalentMaps f g) (d : EquivalentMaps h k) :
    EquivalentMaps (adjoinMaps f h) (adjoinMaps g k) ∧
    EquivalentMaps (f ∘ h) (g ∘ k) ∧ EquivalentMaps (reverseMap f) (reverseMap g) :=
  ⟨fun x => .pair (e x) (d x),fun x => (hf.1 _ _ (d x)).trans (e _),
    fun x => mirror_congr (e x)⟩

theorem device_closure {f g : Term → Term} (hf : AddMap f) (hg : AddMap g) :
    AddMap (adjoinMaps f g) ∧ AddMap (reverseMap f) ∧ AddMap (f ∘ g) := by
  refine ⟨⟨fun _ _ e => .pair (hf.1 _ _ e) (hg.1 _ _ e),?_⟩,?_,compose_add (f:=f) (g:=g) hf hg⟩
  · exact fun x y => (Eqv.pair (hf.2 _ _) (hg.2 _ _)).trans (shuffle _ _ _ _)
  · exact compose_add (f:=act b) (g:=f) (lawful b) hf

theorem sum_laws (f g h : Term → Term) :
    EquivalentMaps (adjoinMaps f g) (adjoinMaps g f) ∧
    EquivalentMaps (adjoinMaps (adjoinMaps f g) h) (adjoinMaps f (adjoinMaps g h)) ∧
    EquivalentMaps (adjoinMaps f (act c)) f ∧
    EquivalentMaps (adjoinMaps f (reverseMap f)) (act c) :=
  ⟨fun _ => .swap _ _,fun _ => .assoc _ _ _,fun _ => neutral _,fun _ => opposite _⟩

theorem product_laws {f g : Term → Term} (hf : AddMap f) (hg : AddMap g)
    (h : Term → Term) :
    EquivalentMaps (f ∘ g) (g ∘ f) ∧
    EquivalentMaps ((f ∘ g) ∘ h) (f ∘ (g ∘ h)) ∧
    EquivalentMaps (f ∘ act a) f ∧ EquivalentMaps (act a ∘ f) f ∧
    EquivalentMaps (f ∘ adjoinMaps g h) (adjoinMaps (f ∘ g) (f ∘ h)) ∧
    EquivalentMaps (adjoinMaps f g ∘ h) (adjoinMaps (f ∘ h) (g ∘ h)) :=
  ⟨same_order hf hg,fun _ => .refl _,fun _ => .refl _,fun _ => .refl _,
    fun _ => hf.2 _ _,fun _ => .refl _⟩

theorem code_at_b (p : Term) : act (mirror p) b = p := by
  rw [act_reverse,reverse_twice]

theorem compose_at_b (p q : Term) :
    act (mirror p) (act (mirror q) b) ≃ₛ law b p q := by
  rw [code_at_b]
  exact acted_mirror _ _

theorem internal_no_half (x : Term) : ¬ x ◇ x ≃ₛ a := by
  intro h
  have d := (build_mark (a ◇ a) x).mp h
  rcases d with h|h
  · exact (by decide : normal (a ◇ a) ≠ normal a) ((normal_iff _ _).mp h.1)
  · exact (by decide : normal (a ◇ a) ≠ normal b) ((normal_iff _ _).mp h.1)

end Splitting
