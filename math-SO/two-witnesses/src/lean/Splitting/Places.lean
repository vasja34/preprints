import Splitting.Instructions

/-!
Two supplied assemblies and two returned assemblies.
All equalities of assemblies use the reversible trades on nonempty terms.
Each pair in an instruction table is a column, in output order.
-/
namespace Splitting.Actions
open Splitting Splitting.Term

abbrev Places := Term × Term
abbrev Instructions := Places × Places

def PlaceEq (x y : Places) : Prop :=
  x.1 ≃ₛ y.1 ∧ x.2 ≃ₛ y.2

def InstructionEq (p q : Instructions) : Prop :=
  PlaceEq p.1 q.1 ∧ PlaceEq p.2 q.2

def DeviceEq (f g : Places → Places) : Prop :=
  ∀ x, PlaceEq (f x) (g x)

def placeJoin (x y : Places) : Places := (x.1 ◇ y.1, x.2 ◇ y.2)

def placeReverse (x : Places) : Places := (mirror x.1, mirror x.2)

/-- The two inputs are joined simultaneously, first with first and second with second. -/
def JointAdd (f : Places → Places) : Prop :=
  (∀ x y, PlaceEq x y → PlaceEq (f x) (f y)) ∧
  ∀ x y, PlaceEq (f (placeJoin x y)) (placeJoin (f x) (f y))

def readInstructions (f : Places → Places) : Instructions :=
  (f (a, c), f (c, a))

def applyRow (p q : Term) (x : Places) : Term :=
  act p x.1 ◇ act q x.2

def applyInstructions (p : Instructions) (x : Places) : Places :=
  (applyRow p.1.1 p.2.1 x, applyRow p.1.2 p.2.2 x)

theorem place_equivalence : Equivalence PlaceEq :=
  ⟨fun _ => ⟨.refl _, .refl _⟩,
   fun h => ⟨h.1.symm, h.2.symm⟩,
   fun h k => ⟨h.1.trans k.1, h.2.trans k.2⟩⟩

theorem instruction_equivalence : Equivalence InstructionEq :=
  ⟨fun _ => ⟨place_equivalence.refl _, place_equivalence.refl _⟩,
   fun h => ⟨place_equivalence.symm h.1, place_equivalence.symm h.2⟩,
   fun h k => ⟨place_equivalence.trans h.1 k.1, place_equivalence.trans h.2 k.2⟩⟩

theorem device_equivalence : Equivalence DeviceEq :=
  ⟨fun _ _ => place_equivalence.refl _,
   fun h x => place_equivalence.symm (h x),
   fun h k x => place_equivalence.trans (h x) (k x)⟩

theorem places_join_congr {x y u v : Places} (h : PlaceEq x y) (k : PlaceEq u v) :
    PlaceEq (placeJoin x u) (placeJoin y v) :=
  ⟨.pair h.1 k.1, .pair h.2 k.2⟩

theorem places_reverse_congr {x y : Places} (h : PlaceEq x y) :
    PlaceEq (placeReverse x) (placeReverse y) :=
  ⟨mirror_congr h.1, mirror_congr h.2⟩

theorem places_shuffle (x y u v : Places) :
    PlaceEq (placeJoin (placeJoin x y) (placeJoin u v))
      (placeJoin (placeJoin x u) (placeJoin y v)) :=
  ⟨shuffle _ _ _ _, shuffle _ _ _ _⟩

theorem instruction_term_congr {p q x y : Term} (hp : p ≃ₛ q) (hx : x ≃ₛ y) :
    act p x ≃ₛ act q y :=
  (change_code hp x).trans (change_data q hx)

theorem apply_congr {p q : Instructions} {x y : Places}
    (hp : InstructionEq p q) (hx : PlaceEq x y) :
    PlaceEq (applyInstructions p x) (applyInstructions q y) :=
  ⟨.pair (instruction_term_congr hp.1.1 hx.1) (instruction_term_congr hp.2.1 hx.2),
   .pair (instruction_term_congr hp.1.2 hx.1) (instruction_term_congr hp.2.2 hx.2)⟩

theorem row_add (p q : Term) (x y : Places) :
    applyRow p q (placeJoin x y) ≃ₛ applyRow p q x ◇ applyRow p q y :=
  (Eqv.pair (join_data p x.1 y.1) (join_data q x.2 y.2)).trans (shuffle _ _ _ _)

theorem apply_joint (p : Instructions) : JointAdd (applyInstructions p) :=
  ⟨fun _ _ h => apply_congr (instruction_equivalence.refl p) h,
   fun x y => ⟨row_add _ _ x y, row_add _ _ x y⟩⟩

/-- The two one-place tests need only structural equivalence of the results. -/
theorem instruction_marks (p : Term) : act p a ≃ₛ p ∧ act p b ≃ₛ mirror p := by
  induction p with
  | a | b | c => exact ⟨.refl _, .refl _⟩
  | join _ _ i j => exact ⟨.pair i.1 j.1, .pair i.2 j.2⟩

theorem instruction_swap (p x : Term) : act p x ≃ₛ act x p := by
  induction x with
  | a => exact (instruction_marks p).1
  | b => exact (instruction_marks p).2
  | c => exact act_neutral p
  | join _ _ i j => exact (join_data p _ _).trans (.pair i j)

theorem row_marks (p q : Term) :
    applyRow p q (a, c) ≃ₛ p ∧ applyRow p q (c, a) ≃ₛ q :=
  ⟨(Eqv.pair (instruction_marks p).1 (act_neutral q)).trans (neutral p),
   (Eqv.pair (act_neutral p) (instruction_marks q).1).trans (first_neutral q)⟩

theorem read_apply (p : Instructions) :
    InstructionEq (readInstructions (applyInstructions p)) p :=
  ⟨⟨(row_marks p.1.1 p.2.1).1, (row_marks p.1.2 p.2.2).1⟩,
   ⟨(row_marks p.1.1 p.2.1).2, (row_marks p.1.2 p.2.2).2⟩⟩

/-- Both restrictions use the actual letter c in the other place. -/
theorem row_represent {f : Places → Term}
    (hc : ∀ x y, PlaceEq x y → f x ≃ₛ f y)
    (hj : ∀ x y, f (placeJoin x y) ≃ₛ f x ◇ f y) (x : Places) :
    f x ≃ₛ applyRow (f (a, c)) (f (c, a)) x := by
  have left : AddMap (fun u => f (u, c)) :=
    ⟨fun _ _ h => hc _ _ ⟨h, .refl _⟩,
     fun u v => (hc (u ◇ v, c) (placeJoin (u, c) (v, c))
       ⟨.refl _, cc.symm⟩).trans (hj _ _)⟩
  have right : AddMap (fun v => f (c, v)) :=
    ⟨fun _ _ h => hc _ _ ⟨.refl _, h⟩,
     fun u v => (hc (c, u ◇ v) (placeJoin (c, u) (c, v))
       ⟨cc.symm, .refl _⟩).trans (hj _ _)⟩
  have cut : PlaceEq x (placeJoin (x.1, c) (c, x.2)) :=
    ⟨(neutral _).symm, (first_neutral _).symm⟩
  exact (hc _ _ cut).trans ((hj _ _).trans
    (.pair ((from_mark left _).trans (instruction_swap _ _))
           ((from_mark right _).trans (instruction_swap _ _))))

theorem apply_read {f : Places → Places} (hf : JointAdd f) :
    DeviceEq f (applyInstructions (readInstructions f)) :=
  fun x =>
    ⟨row_represent (f := fun t => (f t).1)
       (fun u v h => (hf.1 u v h).1) (fun u v => (hf.2 u v).1) x,
     row_represent (f := fun t => (f t).2)
       (fun u v h => (hf.1 u v h).2) (fun u v => (hf.2 u v).2) x⟩

theorem read_congr {f g : Places → Places} (h : DeviceEq f g) :
    InstructionEq (readInstructions f) (readInstructions g) :=
  ⟨h (a, c), h (c, a)⟩

theorem instructions_iff (p q : Instructions) :
    DeviceEq (applyInstructions p) (applyInstructions q) ↔ InstructionEq p q := by
  constructor
  · intro h
    exact instruction_equivalence.trans (instruction_equivalence.symm (read_apply p))
      (instruction_equivalence.trans (read_congr h) (read_apply q))
  · exact fun h x => apply_congr h (place_equivalence.refl x)

theorem two_tests_iff {f g : Places → Places} (hf : JointAdd f) (hg : JointAdd g) :
    DeviceEq f g ↔ PlaceEq (f (a, c)) (g (a, c)) ∧ PlaceEq (f (c, a)) (g (c, a)) := by
  constructor
  · exact fun h => read_congr h
  · intro h
    change InstructionEq (readInstructions f) (readInstructions g) at h
    exact device_equivalence.trans (apply_read hf)
      (device_equivalence.trans ((instructions_iff _ _).mpr h)
        (device_equivalence.symm (apply_read hg)))

theorem joint_transport {f g : Places → Places} (h : DeviceEq f g) (hg : JointAdd g) :
    JointAdd f :=
  ⟨fun x y e => place_equivalence.trans (h x)
    (place_equivalence.trans (hg.1 x y e) (place_equivalence.symm (h y))),
   fun x y => place_equivalence.trans (h _)
    (place_equivalence.trans (hg.2 x y)
      (places_join_congr (place_equivalence.symm (h x)) (place_equivalence.symm (h y))))⟩

/-- A specified table represents the device exactly when the law and both tests hold. -/
theorem prescribed_instructions_iff (f : Places → Places) (p : Instructions) :
    DeviceEq f (applyInstructions p) ↔ JointAdd f ∧ InstructionEq (readInstructions f) p := by
  constructor
  · intro h
    exact ⟨joint_transport h (apply_joint p),
      instruction_equivalence.trans (read_congr h) (read_apply p)⟩
  · rintro ⟨hf, h⟩
    exact device_equivalence.trans (apply_read hf) ((instructions_iff _ _).mpr h)

/-- The instruction table is unique up to the four structural comparisons. -/
theorem joint_iff_unique (f : Places → Places) :
    JointAdd f ↔ ∃ p : Instructions, DeviceEq f (applyInstructions p) ∧
      ∀ q, DeviceEq f (applyInstructions q) ↔ InstructionEq p q := by
  constructor
  · intro hf
    refine ⟨readInstructions f, apply_read hf, fun q => ?_⟩
    exact ⟨fun h => ((prescribed_instructions_iff f q).mp h).2,
      fun h => (prescribed_instructions_iff f q).mpr ⟨hf, h⟩⟩
  · rintro ⟨p, h, _⟩
    exact joint_transport h (apply_joint p)

def joinInstructions (p q : Instructions) : Instructions :=
  (placeJoin p.1 q.1, placeJoin p.2 q.2)

def reverseInstructions (p : Instructions) : Instructions :=
  (placeReverse p.1, placeReverse p.2)

/-- The right device acts first. Each of its two columns is a valid pair of inputs. -/
def composeInstructions (p q : Instructions) : Instructions :=
  (applyInstructions p q.1, applyInstructions p q.2)

def joinDevices (f g : Places → Places) (x : Places) : Places :=
  placeJoin (f x) (g x)

def reverseDevice (f : Places → Places) (x : Places) : Places :=
  placeReverse (f x)

theorem instructions_compatible {p p' q q' : Instructions}
    (h : InstructionEq p p') (k : InstructionEq q q') :
    InstructionEq (joinInstructions p q) (joinInstructions p' q') ∧
    InstructionEq (reverseInstructions p) (reverseInstructions p') ∧
    InstructionEq (composeInstructions p q) (composeInstructions p' q') :=
  ⟨⟨places_join_congr h.1 k.1, places_join_congr h.2 k.2⟩,
   ⟨places_reverse_congr h.1, places_reverse_congr h.2⟩,
   ⟨apply_congr h k.1, apply_congr h k.2⟩⟩

theorem devices_compatible {f f' g g' : Places → Places}
    (hf : JointAdd f) (h : DeviceEq f f') (k : DeviceEq g g') :
    DeviceEq (joinDevices f g) (joinDevices f' g') ∧
    DeviceEq (reverseDevice f) (reverseDevice f') ∧
    DeviceEq (f ∘ g) (f' ∘ g') :=
  ⟨fun x => places_join_congr (h x) (k x),
   fun x => places_reverse_congr (h x),
   fun x => place_equivalence.trans (hf.1 _ _ (k x)) (h _)⟩

theorem devices_closed {f g : Places → Places} (hf : JointAdd f) (hg : JointAdd g) :
    JointAdd (joinDevices f g) ∧ JointAdd (reverseDevice f) ∧ JointAdd (f ∘ g) :=
  ⟨⟨fun x y e => places_join_congr (hf.1 x y e) (hg.1 x y e),
    fun x y => place_equivalence.trans (places_join_congr (hf.2 x y) (hg.2 x y))
      (places_shuffle _ _ _ _)⟩,
   ⟨fun x y e => places_reverse_congr (hf.1 x y e),
    fun x y => places_reverse_congr (hf.2 x y)⟩,
   ⟨fun x y e => hf.1 _ _ (hg.1 x y e),
    fun x y => place_equivalence.trans (hf.1 _ _ (hg.2 x y)) (hf.2 _ _)⟩⟩

theorem apply_join (p q : Instructions) :
    DeviceEq (applyInstructions (joinInstructions p q))
      (joinDevices (applyInstructions p) (applyInstructions q)) :=
  fun _ => ⟨shuffle _ _ _ _, shuffle _ _ _ _⟩

theorem mirror_instruction (p x : Term) :
    act (mirror p) x ≃ₛ mirror (act p x) :=
  inverse_unique (change_code (opposite p) x)

theorem apply_reverse (p : Instructions) :
    DeviceEq (applyInstructions (reverseInstructions p))
      (reverseDevice (applyInstructions p)) :=
  fun _ => ⟨.pair (mirror_instruction _ _) (mirror_instruction _ _),
            .pair (mirror_instruction _ _) (mirror_instruction _ _)⟩

theorem apply_compose (p q : Instructions) :
    DeviceEq (applyInstructions (composeInstructions p q))
      (applyInstructions p ∘ applyInstructions q) := by
  have h := (devices_closed (apply_joint p) (apply_joint q)).2.2
  have r : InstructionEq (readInstructions (applyInstructions p ∘ applyInstructions q))
      (composeInstructions p q) :=
    ⟨(apply_joint p).1 _ _ (read_apply q).1, (apply_joint p).1 _ _ (read_apply q).2⟩
  exact device_equivalence.symm
    (device_equivalence.trans (apply_read h) ((instructions_iff _ _).mpr r))

def neutralInstructions : Instructions := ((c, c), (c, c))
def unitInstructions : Instructions := ((a, c), (c, a))

theorem apply_constants :
    DeviceEq (applyInstructions neutralInstructions) (fun _ => (c, c)) ∧
    DeviceEq (applyInstructions unitInstructions) id :=
  ⟨fun _ => ⟨cc, cc⟩, fun _ => ⟨neutral _, first_neutral _⟩⟩

theorem devices_add_laws (f g h : Places → Places) :
    DeviceEq (joinDevices f g) (joinDevices g f) ∧
    DeviceEq (joinDevices (joinDevices f g) h) (joinDevices f (joinDevices g h)) ∧
    DeviceEq (joinDevices f (fun _ => (c, c))) f ∧
    DeviceEq (joinDevices f (reverseDevice f)) (fun _ => (c, c)) :=
  ⟨fun _ => ⟨.swap _ _, .swap _ _⟩,
   fun _ => ⟨.assoc _ _ _, .assoc _ _ _⟩,
   fun _ => ⟨neutral _, neutral _⟩,
   fun _ => ⟨opposite _, opposite _⟩⟩

theorem devices_compose_laws {f : Places → Places} (hf : JointAdd f)
    (g h : Places → Places) :
    DeviceEq ((f ∘ g) ∘ h) (f ∘ (g ∘ h)) ∧
    DeviceEq (id ∘ f) f ∧ DeviceEq (f ∘ id) f ∧
    DeviceEq (f ∘ joinDevices g h) (joinDevices (f ∘ g) (f ∘ h)) ∧
    DeviceEq (joinDevices f g ∘ h) (joinDevices (f ∘ h) (g ∘ h)) :=
  ⟨fun _ => place_equivalence.refl _, fun _ => place_equivalence.refl _,
   fun _ => place_equivalence.refl _, fun _ => hf.2 _ _, fun _ => place_equivalence.refl _⟩

end Splitting.Actions
