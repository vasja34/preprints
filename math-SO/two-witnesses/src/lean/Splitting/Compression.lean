import Splitting.Runs

open Splitting Splitting.Term
namespace Splitting.Actions.Compression

def Collector (f : Term → Term → Term) : Prop :=
  (∀ x x' y y', x ≃ₛ x' → y ≃ₛ y' → f x y ≃ₛ f x' y') ∧
  ∀ x u y v, f (x ◇ u) (y ◇ v) ≃ₛ f x y ◇ f u v

theorem axes {f : Term → Term → Term} (hf : Collector f) :
    AddMap (fun x => f x c) ∧ AddMap (f c) := by
  exact ⟨⟨fun x y h => hf.1 x y c c h (.refl _),
    fun x y => (hf.1 _ _ _ _ (.refl _) cc.symm).trans (hf.2 x y c c)⟩,
    ⟨fun x y h => hf.1 c c x y (.refl _) h,
    fun x y => (hf.1 _ _ _ _ cc.symm (.refl _)).trans (hf.2 c c x y)⟩⟩

theorem expression {f : Term → Term → Term} (hf : Collector f) (x y : Term) :
    f x y ≃ₛ act (f a c) x ◇ act (f c a) y :=
  (hf.1 _ _ _ _ (neutral x).symm (first_neutral y).symm).trans
    ((hf.2 x c c y).trans (.pair (represent (axes hf).1 x) (represent (axes hf).2 y)))

theorem cross (p q : Term) : act p q ◇ act q (mirror p) ≃ₛ c :=
  (Eqv.pair (interchange p q) (must_reverse (lawful q) p)).trans (opposite _)

theorem collision {f : Term → Term → Term} (hf : Collector f) :
    ∃ x y, (¬ x ≃ₛ c ∨ ¬ y ≃ₛ c) ∧ f x y ≃ₛ f c c := by
  have zero : f c c ≃ₛ c := must_fix (axes hf).2
  by_cases hx : f a c ≃ₛ c
  · exact ⟨a,c,.inl distinct_letters.2.2,hx.trans zero.symm⟩
  · have h : ¬ mirror (f a c) ≃ₛ c := by
      intro e
      have k := mirror_congr e
      rw [reverse_twice] at k
      exact hx k
    exact ⟨f c a,mirror (f a c),.inr h,
      (expression hf _ _).trans ((cross _ _).trans zero.symm)⟩

theorem no_spanning {f g : Term → Term} (hf : AddMap f) (hg : AddMap g) :
    ¬ ((∃ x, f x ≃ₛ a ∧ g x ≃ₛ c) ∧ (∃ y, f y ≃ₛ c ∧ g y ≃ₛ a)) := by
  rintro ⟨⟨x,hx,ex⟩,⟨y,_,ey⟩⟩
  have zx : ¬ x ≃ₛ c := fun h => distinct_letters.2.2
    (hx.symm.trans ((hf.1 _ _ h).trans (must_fix hf)))
  have q : g a ≃ₛ c := ((no_zero _ _).mp ((represent hg x).symm.trans ex)).resolve_right zx
  exact distinct_letters.2.2 (ey.symm.trans ((represent hg y).trans (change_code q y)))

theorem single_square (p : Term) : ¬ act p p ≃ₛ b := by
  rw [normal_iff, trace_correct]
  change ¬ traceShape (normal p) (normal p) = Form.neg Run.tip
  cases normal p <;> simp [traceShape]

theorem no_single_turn {f : Term → Term} (hf : AddMap f) :
    ¬ ∀ x, f (f x) ≃ₛ mirror x :=
  fun turn => single_square (f a) ((represent hf (f a)).symm.trans (turn a))

def J (u : Term × Term) := (mirror u.2,u.1)
def S (u : Term × Term) := (mirror u.2,u.1 ◇ mirror u.2)

def Joint (f : Term × Term → Term × Term) :=
  Collector (fun x y => (f (x,y)).1) ∧ Collector (fun x y => (f (x,y)).2)

def JointEq (a b : Term × Term) := a.1 ≃ₛ b.1 ∧ a.2 ≃ₛ b.2

def PointJoin (a b : Term × Term) := (a.1 ◇ b.1,a.2 ◇ b.2)

theorem roots_lawful : Joint J ∧ Joint S := by
  have h : Collector (fun _ y => mirror y) :=
    ⟨fun _ _ _ _ _ t => mirror_congr t, fun _ _ _ _ => .refl _⟩
  exact ⟨⟨h,⟨fun _ _ _ _ t _ => t, fun _ _ _ _ => .refl _⟩⟩,
         ⟨h,⟨fun _ _ _ _ u v => Eqv.pair u (mirror_congr v),
          fun x u y v => shuffle x u (mirror y) (mirror v)⟩⟩⟩

theorem pair_turn (u : Term × Term) :
    JointEq (J (J u)) (mirror u.1,mirror u.2) :=
  ⟨.refl _,.refl _⟩

theorem pair_third (u : Term × Term) :
    JointEq (PointJoin (PointJoin (S (S u)) (S u)) u) (c,c) := by
  rcases u with ⟨x,y⟩
  let z := x ◇ mirror y
  change (mirror z ◇ mirror y ◇ x ≃ₛ c) ∧ ((mirror y ◇ mirror z) ◇ z ◇ y ≃ₛ c)
  have e (t : Term) : mirror t ◇ t ≃ₛ c := (Eqv.swap _ _).trans (opposite _)
  have g : (mirror y ◇ mirror z) ◇ z ≃ₛ mirror y :=
    (Eqv.assoc _ _ _).trans ((Eqv.pair (.refl _) (e z)).trans (neutral _))
  exact ⟨(Eqv.assoc _ _ _).trans ((Eqv.pair (.refl _) (.swap _ _)).trans (e z)),
         (Eqv.pair g (.refl _)).trans (e y)⟩

theorem distinct_orders :
    ¬ JointEq (J (S (a,c))) (S (J (a,c))) := by
  intro e
  have bad : c ≃ₛ c ◇ b := e.2
  have cb : c ≃ₛ b := bad.trans (first_neutral b)
  exact distinct_letters.2.2 (mirror_congr cb.symm)

end Splitting.Actions.Compression
