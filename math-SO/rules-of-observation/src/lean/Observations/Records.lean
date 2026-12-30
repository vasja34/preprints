import Observations.Deduction

/-! Records, the two universal repairs, and the four questions that
only need structural comparison and equality of complete records. -/
namespace Observations.Deduction
open Term
variable {α β γ : Type} {x y z : Term α} {R J : Term α → Term α → Prop}
variable {S : α → Term α → Prop}

def Tie (f : Term α → β) (x y : Term α) := f x = f y

theorem tie_equivalence (f : Term α → β) : Equivalence (Tie f) :=
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h g => Eq.trans h g⟩

theorem after_equivalence (u : Equivalence R) : Equivalence (After R) :=
  ⟨fun _ _ => u.refl _,fun h c => u.symm (h c),fun h g c => u.trans (h c) (g c)⟩

theorem after_structural (e : ∀ {x y}, Derive S x y → R x y)
    (d : Derive S x y) : After R x y := fun c => e (.wrap c d)

def Joins (f : Term α → β) :=
  ∀ a b : β, (∃ x, f x = a) → (∃ y, f y = b) →
    ∃ v : β, (∀ x y, f x = a → f y = b → f (add x y) = v) ∧
      (∀ z : β, (∀ x y, f x = a → f y = b → f (add x y) = z) → z = v)

theorem stable_iff_join (f : Term α → β) : Stable (Tie f) ↔ Joins f := by
  constructor
  · rintro h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨f (add x y),?_,fun _ p => (p x y rfl rfl).symm⟩
    intro u v eu ev
    exact Eq.trans (h eu v).1 (h ev x).2
  intro g u v e w
  obtain ⟨_,a,_⟩ := g (f v) (f w) ⟨v,rfl⟩ ⟨w,rfl⟩
  obtain ⟨_,b,_⟩ := g (f w) (f v) ⟨w,rfl⟩ ⟨v,rfl⟩
  exact ⟨(a u w e rfl).trans (a v w rfl rfl).symm,
    (b w u rfl e).trans (b w v rfl rfl).symm⟩

inductive Forget (R : Term α → Term α → Prop) : Term α → Term α → Prop where
  | tie {x y : Term α} : R x y → Forget R x y
  | same (x : Term α) : Forget R x x
  | back {x y : Term α} : Forget R x y → Forget R y x
  | chain {x y z : Term α} : Forget R x y → Forget R y z → Forget R x z
  | left {x y : Term α} (w) : Forget R x y → Forget R (add x w) (add y w)
  | right {x y : Term α} (w) : Forget R x y → Forget R (add w x) (add w y)

theorem forget_equivalence (R : Term α → Term α → Prop) : Equivalence (Forget R) :=
  ⟨Forget.same,Forget.back,Forget.chain⟩

theorem forget_stable (R : Term α → Term α → Prop) : Stable (Forget R) :=
  fun e w => ⟨.left w e,.right w e⟩

theorem smallest (u : Equivalence J) (p : Stable J)
    (h : ∀ {x y}, R x y → J x y) (d : Forget R x y) : J x y := by
  induction d with
  | tie e => exact h e
  | same _ => exact u.refl _
  | back _ ih => exact u.symm ih
  | chain _ _ i j => exact u.trans i j
  | left w _ i => exact (p i w).1
  | right w _ i => exact (p i w).2

def addOnce (w : Option (Term α)) (x : Term α) :=
  match w with
  | none => x
  | some u => add x u

def common (R : Term α → Term α → Prop) (ps : List (Term α × Term α)) :=
  ∃ w, ∀ p ∈ ps, ¬R (addOnce w p.1) (addOnce w p.2)

theorem one_hole (S : α → Term α → Prop) (c : Context α) :
    ∃ w, ∀ z, Derive S (plug z c) (addOnce w z) := by
  induction c with
  | hole => exact ⟨none,fun _ => .same _⟩
  | left c u ih =>
    obtain ⟨_|a,d⟩ := ih
    · exact ⟨some u,fun z => .wrap (.left .hole u) (d z)⟩
    exact ⟨some (add a u),fun z =>
      .chain (.wrap (.left .hole u) (d z)) (.base (.group z a u))⟩
  | right u c ih =>
    obtain ⟨_|a,d⟩ := ih
    · exact ⟨some u,fun z => .chain (.base (.exchange u _)) (.wrap (.left .hole u) (d z))⟩
    exact ⟨some (add a u),fun z => .chain (.base (.exchange u _))
      (.chain (.wrap (.left .hole u) (d z)) (.base (.group z a u)))⟩

theorem single_context (u : Equivalence R) (e : ∀ {x y}, Derive S x y → R x y) :
    After R x y ↔ ∀ w, R (addOnce w x) (addOnce w y) := by
  constructor
  · intro h w
    cases w with
    | none => exact h .hole
    | some v => exact h (.left .hole v)
  intro h c
  obtain ⟨w,d⟩ := one_hole S c
  exact u.trans (e (d x)) (u.trans (h w) (u.symm (e (d y))))

def membership (R : Term α → Term α → Prop) (x : Term α) := fun z => R x z

theorem recover_record (u : Equivalence R) : Tie (membership R) x y ↔ R x y := by
  constructor
  · intro h
    exact (Iff.of_eq (congrFun h y)).mpr (u.refl _)
  intro h
  exact funext fun _ => propext ⟨u.trans (u.symm h),u.trans h⟩

inductive Request (α : Type) where
  | structureOf (x y : Term α)
  | reading (x y : Term α)
  | contexts (x y : Term α)
  | oneAddition (ps : List (Term α × Term α))

def answer (S : α → Term α → Prop) (R : Term α → Term α → Prop) : Request α → Prop
  | .structureOf x y => Derive S x y
  | .reading x y => R x y
  | .contexts x y => After R x y
  | .oneAddition ps => common R ps

theorem four_questions (S : α → Term α → Prop) :
    (∀ r, answer S R r ↔ answer S J r) ↔ ∀ x y, R x y ↔ J x y := by
  refine ⟨fun e x y => e (.reading x y),fun e r => ?_⟩
  have h : R = J := funext fun a => funext fun b => propext (e a b)
  rw [h]

end Observations.Deduction
