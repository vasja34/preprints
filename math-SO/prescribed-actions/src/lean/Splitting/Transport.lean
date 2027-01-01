import Std

namespace Splitting.Transport

-- q merges labels, j gives the redirected rules. The statement is pointwise.
def Commutes {A : Type} (p x : A → A) : Prop := ∀ a, x (p a) = p (x a)

def Realizes {A G : Type} (p : A → A) (pi : A → G)
    (allowed : (A → A) → Prop) (f : G → G) : Prop :=
  ∃ x, allowed x ∧ Commutes p x ∧ ∀ a, pi (x a) = f (pi a)

theorem move {A B G : Type} (q : B → A) (j : A → B)
    (pi : A → G) (pj : B → G) (u : (A → A) → Prop) (v : (B → B) → Prop)
    (back : ∀ b, pi (q b) = pj b) (send : ∀ a, pj (j a) = pi a)
    (ok : ∀ x, u x → v (j ∘ x ∘ q)) (f : G → G)
    (h : Realizes (q ∘ j) pi u f) : Realizes (j ∘ q) pj v f := by
  obtain ⟨x,hx,hc,he⟩ := h
  refine ⟨j ∘ x ∘ q,ok x hx,?_,?_⟩
  · intro b
    exact congrArg j (hc (q b))
  · intro b
    exact (send (x (q b))).trans ((he (q b)).trans (congrArg f (back b)))

theorem same_actions {A B G : Type} (q : B → A) (j : A → B)
    (pi : A → G) (pj : B → G) (u : (A → A) → Prop) (v : (B → B) → Prop)
    (back : ∀ b, pi (q b) = pj b) (send : ∀ a, pj (j a) = pi a)
    (forward : ∀ x, u x → v (j ∘ x ∘ q)) (reverse : ∀ x, v x → u (q ∘ x ∘ j))
    (f : G → G) :
    Realizes (q ∘ j) pi u f ↔ Realizes (j ∘ q) pj v f :=
  ⟨move q j pi pj u v back send forward f, move j q pj pi v u send back reverse f⟩

theorem stationary {A B : Type} (q : B → A) (j : A → B) (x : A)
    (hx : q (j x) = x) : j (q (j x)) = j x ∧ q (j x) = x :=
  ⟨congrArg j hx,hx⟩

theorem same_mark {A B G : Type} (q : B → A) (j : A → B)
    (pi : A → G) (pj : B → G) (back : ∀ b, pi (q b) = pj b)
    (send : ∀ a, pj (j a) = pi a) (g : G) :
    (∃ a, q (j a) = a ∧ pi a = g) ↔ ∃ b, j (q b) = b ∧ pj b = g := by
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨j a,congrArg j h,(send a).trans e⟩
  · rintro ⟨b,h,e⟩
    exact ⟨q b,congrArg q h,(back b).trans e⟩

end Splitting.Transport
