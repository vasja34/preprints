import Splitting.Rules

namespace Splitting
open Term Form Run

universe u

/-- One occurrence of the observed term. A bare hole is legal. -/
inductive Hole where
  | bare
  | after (h : Hole) (y : Term)
  | before (x : Term) (h : Hole)

def plug : Hole → Term → Term
  | .bare, x => x
  | .after h y, x => plug h x ◇ y
  | .before y h, x => y ◇ plug h x

def nest : Hole → Hole → Hole
  | .bare, d => d
  | .after h y, d => .after (nest h d) y
  | .before y h, d => .before y (nest h d)

theorem nesting (h d : Hole) (x : Term) : plug (nest h d) x = plug h (plug d x) := by
  induction h <;> simp_all [plug, nest]

theorem plug_eqv {x y : Term} (e : x ≃ₛ y) (h : Hole) : plug h x ≃ₛ plug h y := by
  induction h with
  | bare => exact e
  | after _ _ ih => exact .pair ih (.refl _)
  | before _ _ ih => exact .pair (.refl _) ih

/-- The answer may itself be the tuple of all answers in a protocol. -/
def Respects {U : Type u} (f : Term → U) : Prop :=
  ∀ x y, x ≃ₛ y → f x = f y

def Stable {U : Type u} (f : Term → U) : Prop :=
  ∀ x y z, f x = f y → f (x ◇ z) = f (y ◇ z)

def SameIn {U : Type u} (f : Term → U) (x y : Term) : Prop :=
  ∀ h, f (plug h x) = f (plug h y)

theorem contexts_equivalence {U : Type u} (f : Term → U) : Equivalence (SameIn f) :=
  ⟨fun _ _ => rfl, fun h d => (h d).symm, fun h k d => (h d).trans (k d)⟩

theorem contexts_object {U : Type u} {f : Term → U} (hf : Respects f) {x y : Term}
    (e : x ≃ₛ y) : SameIn f x y :=
  fun h => hf _ _ (plug_eqv e h)

theorem contexts_agree {U : Type u} (f : Term → U) {x y : Term}
    (e : SameIn f x y) : f x = f y := e .bare

theorem contexts_closed {U : Type u} {f : Term → U} {x y : Term}
    (e : SameIn f x y) (d : Hole) : SameIn f (plug d x) (plug d y) := by
  intro h
  simpa only [nesting] using e (nest h d)

theorem coarsest {U : Type u} (f : Term → U) (R : Term → Term → Prop)
    (sub : ∀ x y, R x y → f x = f y)
    (closed : ∀ x y, R x y → ∀ h, R (plug h x) (plug h y)) {x y : Term}
    (h : R x y) : SameIn f x y :=
  fun d => sub _ _ (closed x y h d)

theorem stable_iff {U : Type u} (f : Term → U) (hf : Respects f) :
    Stable f ↔ ∀ x y, f x = f y → SameIn f x y := by
  constructor
  · intro j x y h d
    induction d with
    | bare => exact h
    | after _ z ih => exact j _ _ z ih
    | before z _ ih =>
      exact (hf _ _ (.swap z _)).trans ((j _ _ z ih).trans (hf _ _ (.swap _ z)))
  · intro h x y z e
    exact h x y e (.after .bare z)

theorem reduced_read {U : Type u} (f : Term → U) (hf : Respects f) (x : Term) :
    f x = f (showForm (normal x)) := hf _ _ (reduces x)

/-- On appending either noncentral letter the two candidate marks exchange roles. -/
theorem ceiling {U : Type u} (f : Term → U) (hf : Respects f)
    (j : Stable f) (ab : f a = f b) (x : Term) : f x = f c ∨ f x = f a := by
  have ac (t : Term) : f (c ◇ t) = f t := hf _ _ ((Eqv.swap _ _).trans (neutral _))
  have bc : f (a ◇ b) = f c := hf _ _ Eqv.splitC.symm
  have aa : f (a ◇ a) = f c :=
    (j _ _ a ab).trans ((hf _ _ (.swap _ _)).trans bc)
  rw [reduced_read f hf x]
  cases normal x with
  | mid => exact .inl rfl
  | pos n =>
    induction n with
    | tip => exact .inr rfl
    | more n ih =>
      rcases ih with h|h
      · exact .inr ((j _ _ a h).trans (ac a))
      · exact .inl ((j _ _ a h).trans aa)
  | neg n =>
    induction n with
    | tip => exact .inr ab.symm
    | more n ih =>
      rcases ih with h|h
      · exact .inr ((j _ _ b h).trans ((ac b).trans ab.symm))
      · exact .inl ((j _ _ b h).trans bc)

def TwoAnswers {U : Type u} (f : Term → U) : Prop :=
  ∃ x y, f x ≠ f y ∧ ∀ z, f z = f x ∨ f z = f y

theorem two_iff {U : Type u} (f : Term → U) (hf : Respects f)
    (j : Stable f) (ab : f a = f b) : TwoAnswers f ↔ f c ≠ f a := by
  constructor
  · rintro ⟨x,y,h,_⟩ ca
    have one (z) : f z = f a := (ceiling f hf j ab z).elim (·.trans ca) id
    exact h ((one x).trans (one y).symm)
  · exact fun h => ⟨c,a,h,ceiling f hf j ab⟩

def blank (_ : Term) : Bool := false

theorem one_answer : Respects blank ∧ Stable blank ∧ blank a = blank b ∧ ¬ TwoAnswers blank :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, fun ⟨_,_,h,_⟩ => h rfl⟩

/-- The lamp tests the final stack, without consulting a derivation oracle. -/
def lamp (x : Term) : Bool := decide (normal x = mid)

theorem lamp_iff (x : Term) : lamp x = true ↔ x ≃ₛ c := by
  rw [lamp, decide_eq_true_eq, normal_iff]
  rfl

theorem lamp_object : Respects lamp :=
  fun x y e => congrArg (fun s => decide (s = mid)) ((normal_iff x y).mp e)

theorem lamp_unstable : lamp a = lamp b ∧ lamp (a ◇ b) ≠ lamp (b ◇ b) ∧ ¬ Stable lamp :=
  ⟨rfl, by decide, fun h => Bool.noConfusion (show true = false from h a b b rfl)⟩

def spelling : Term → Bool
  | .join _ _ => true
  | _ => false

theorem syntax_trap :
    Stable spelling ∧ spelling a = spelling b ∧ spelling c = spelling a ∧
    spelling (a ◇ a) ≠ spelling a ∧ ¬ Respects spelling :=
  ⟨fun _ _ _ _ => rfl, rfl, rfl, by decide,
    fun h => Bool.noConfusion (show false = true from h _ _ .splitA)⟩

/-- A second light changes state at each A or B and ignores C. -/
def toggle : Term → Bool
  | a | b => true
  | c => false
  | x ◇ y => xor (toggle x) (toggle y)

theorem toggle_object : Respects toggle := by
  intro x y e
  induction e with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | pair _ _ h k => simp only [toggle, h, k]
  | swap x y => exact Bool.xor_comm _ _
  | assoc x y z => exact Bool.xor_assoc _ _ _
  | splitA | splitB | splitC => rfl

theorem toggle_stable : Stable toggle := fun _ _ z h => congrArg (fun u => xor u (toggle z)) h

theorem toggle_two : toggle a = toggle b ∧ TwoAnswers toggle :=
  ⟨rfl, (two_iff toggle toggle_object toggle_stable rfl).mpr (by decide)⟩

end Splitting
