import Splitting.Places
import Splitting.Laws

/-!
The scalar language interpreted by synchronized operators on two supplied places.
The quantifiers on operators range over a specified image. Equality there is
pointwise structural equivalence on all pairs of nonempty assemblies.
-/
namespace Splitting.Actions.Interpret
open Splitting Splitting.Term Splitting.Identities Splitting.Logic

abbrev Operator := Places → Places

def diagonal (p : Term) (u : Places) : Places :=
  (act p u.1, act p u.2)

def encode (d x : Term) : Operator := diagonal (act d x)

/-- A single recipe serves both places. Its class must be a multiple of d. -/
def InImage (d : Term) (f : Operator) : Prop :=
  ∃ p : Term, Fits d p ∧ DeviceEq (diagonal p) f

/-- A stroke transformation commuting with both letters commutes with a whole word. -/
theorem feed_through (g : Form → Form)
    (u : ∀ t, up (g t) = g (up t)) (v : ∀ t, down (g t) = g (down t))
    (p : Term) (s : Form) : feed p (g s) = g (feed p s) := by
  induction p generalizing s with
  | a => exact u s
  | b => exact v s
  | c => rfl
  | join _ y i j => exact (congrArg (feed y) (i s)).trans (j _)

theorem trade_feed {p q : Term} (h : p ≃ₛ q) (s : Form) : feed p s = feed q s := by
  induction h generalizing s with
  | refl => rfl
  | symm _ i => exact (i s).symm
  | trans _ _ i j => exact (i s).trans (j s)
  | @pair _ _ w _ _ _ i j => exact (congrArg (feed w) (i s)).trans (j _)
  | swap x y =>
    have k (z : Form) := (cancel_up z).trans (cancel_down z).symm
    exact feed_through (feed x)
      (fun t => (feed_through up (fun _ => rfl) k x t).symm)
      (fun t => (feed_through down (fun z => (k z).symm) (fun _ => rfl) x t).symm) y s
  | splitC => exact (cancel_up s).symm
  | assoc | splitA | splitB => rfl

/-- Two nonempty normal runs cannot have neutral product, in either direction. -/
theorem neutral_form_product {u v : Form} (h : act (showForm u) (showForm v) ≃ₛ c) :
    u = .mid ∨ v = .mid := by
  have rev (x : Term) (r : Run) : mirror (runOf x r) = runOf (mirror x) r := by
    induction r with
    | tip => rfl
    | more _ i => exact congrArg (fun t => t ◇ mirror x) i
  have middle {x : Term} (w : Form) (hx : x ≃ₛ c) (hw : x ≃ₛ showForm w) :
      w = .mid :=
    (normal_show w).symm.trans (trade_feed (hw.symm.trans hx) .mid)
  cases u with
  | mid => exact .inl rfl
  | pos r =>
    cases v with
    | mid => exact .inr rfl
    | pos s => nomatch middle (.pos (copiesOf r s)) h (substitute_run a a a r s rfl)
    | neg s => nomatch middle (.neg (copiesOf r s)) h (substitute_run a b b r s rfl)
  | neg r =>
    cases v with
    | mid => exact .inr rfl
    | pos s => nomatch middle (.neg (copiesOf r s)) h (substitute_run b a b r s (rev a s))
    | neg s => nomatch middle (.pos (copiesOf r s)) h (substitute_run b b a r s (rev b s))

theorem reflects_zero {d x : Term} (hd : ¬ d ≃ₛ c) (h : act d x ≃ₛ c) : x ≃ₛ c := by
  have reduced (p : Term) (hp : normal p = .mid) : p ≃ₛ c := by
    have r := reduces p
    rw [hp] at r
    exact r
  have t := neutral_form_product
    ((instruction_term_congr (reduces d) (reduces x)).symm.trans h)
  exact reduced x (t.resolve_left (fun eq => hd (reduced d eq)))

theorem code_reflection {d x y : Term} (hd : ¬ d ≃ₛ c)
    (h : act d x ≃ₛ act d y) : x ≃ₛ y :=
  (Splitting.Marks.offset_zero x y).mp (reflects_zero hd ((join_data d _ _).trans
    ((Eqv.pair h (must_reverse (lawful d) y)).trans (opposite _))))

theorem nest_recipe (p q x : Term) : act (act p q) x ≃ₛ act p (act q x) :=
  (instruction_swap _ _).trans
    ((change_data x (change_data p (instruction_marks q).1.symm)).trans
      (from_mark (compose_add (f := act p) (g := act q) (lawful p) (lawful q)) x).symm)

theorem diagonal_table (p : Term) :
    DeviceEq (diagonal p) (applyInstructions ((p, c), (c, p))) :=
  fun _ => ⟨(neutral _).symm, (first_neutral _).symm⟩

theorem diagonal_joint (p : Term) : JointAdd (diagonal p) :=
  joint_transport (diagonal_table p) (apply_joint _)

theorem diagonal_iff (p q : Term) : DeviceEq (diagonal p) (diagonal q) ↔ p ≃ₛ q :=
  ⟨fun h => (instruction_marks p).1.symm.trans
     ((h (a, c)).1.trans (instruction_marks q).1),
   fun h _ => ⟨change_code h _, change_code h _⟩⟩

theorem encode_congr {d e x y : Term} (de : d ≃ₛ e) (xy : x ≃ₛ y) :
    DeviceEq (encode d x) (encode e y) :=
  (diagonal_iff _ _).mpr (instruction_term_congr de xy)

theorem encode_joint (d x : Term) : JointAdd (encode d x) :=
  diagonal_joint _

theorem encode_eq_iff {d : Term} (hd : ¬ d ≃ₛ c) (x y : Term) :
    DeviceEq (encode d x) (encode d y) ↔ x ≃ₛ y :=
  (diagonal_iff _ _).trans ⟨code_reflection hd, change_data d⟩

theorem reflection_iff (d : Term) :
    (∀ x y, DeviceEq (encode d x) (encode d y) → x ≃ₛ y) ↔ ¬ d ≃ₛ c := by
  constructor
  · intro reflects zero
    have h := reflects a c ((diagonal_iff _ _).mpr
      ((change_code zero a).trans (change_code zero c).symm))
    nomatch trade_feed h .mid
  · exact fun hd x y => (encode_eq_iff hd x y).mp

theorem encode_zero (d : Term) :
    DeviceEq (encode d c) (fun _ => (c, c)) :=
  (diagonal_iff _ c).mpr (act_neutral d)

theorem encode_join (d x y : Term) :
    DeviceEq (encode d (x ◇ y)) (joinDevices (encode d x) (encode d y)) :=
  (diagonal_iff _ _).mpr (join_data d x y)

theorem encode_reverse (d x : Term) :
    DeviceEq (encode d (mirror x)) (reverseDevice (encode d x)) :=
  device_equivalence.trans ((diagonal_iff _ _).mpr (must_reverse (lawful d) x))
    (fun _ => ⟨mirror_instruction _ _, mirror_instruction _ _⟩)

/-- Multiplication at the source uses d once. Encoding its result uses d again. -/
theorem product_recipe (d x y : Term) :
    act d (law d x y) ≃ₛ act (act d x) (act d y) :=
  (change_data d ((nest_recipe d x y).symm.trans
    ((change_code (instruction_swap d x) y).trans (nest_recipe x d y)))).trans
    (nest_recipe d x (act d y)).symm

theorem encode_product (d x y : Term) :
    DeviceEq (encode d (law d x y)) (encode d x ∘ encode d y) :=
  device_equivalence.trans ((diagonal_iff _ _).mpr (product_recipe d x y))
    (fun _ => ⟨nest_recipe _ _ _, nest_recipe _ _ _⟩)

theorem image_iff (d : Term) (f : Operator) :
    InImage d f ↔ ∃ x : Term, DeviceEq (encode d x) f := by
  constructor
  · rintro ⟨p, ⟨x, hx⟩, h⟩
    exact ⟨x, device_equivalence.trans ((diagonal_iff _ p).mpr hx) h⟩
  · rintro ⟨x, h⟩
    exact ⟨act d x, ⟨x, .refl _⟩, h⟩

theorem encode_mem (d x : Term) : InImage d (encode d x) :=
  (image_iff _ _).mpr ⟨x, device_equivalence.refl _⟩

theorem image_joint {d : Term} {f : Operator} (hf : InImage d f) : JointAdd f := by
  obtain ⟨p, _, hp⟩ := hf
  exact joint_transport (device_equivalence.symm hp) (diagonal_joint p)

theorem image_closed {d : Term} {f g : Operator} (hf : InImage d f) (hg : InImage d g) :
    InImage d (fun _ => (c, c)) ∧ InImage d (joinDevices f g) ∧
    InImage d (reverseDevice f) ∧ InImage d (f ∘ g) := by
  obtain ⟨x, hx⟩ := (image_iff _ _).mp hf
  obtain ⟨y, hy⟩ := (image_iff _ _).mp hg
  have h := devices_compatible (encode_joint d x) hx hy
  exact ⟨(image_iff _ _).mpr ⟨c, encode_zero _⟩,
    (image_iff _ _).mpr ⟨x ◇ y, device_equivalence.trans (encode_join _ _ _) h.1⟩,
    (image_iff _ _).mpr ⟨mirror x, device_equivalence.trans (encode_reverse _ _) h.2.1⟩,
    (image_iff _ _).mpr ⟨law d x y, device_equivalence.trans (encode_product _ _ _) h.2.2⟩⟩

variable {V : Type} {n : Nat} {d : Term}

/-- The same expression tree is evaluated using operator operations. -/
def eval (Y : V → Operator) : SheetExpr V → Operator
  | .var i => Y i
  | .zero => fun _ => (c, c)
  | .pair p q => joinDevices (eval Y p) (eval Y q)
  | .bar p => reverseDevice (eval Y p)
  | .prod p q => eval Y p ∘ eval Y q

def TrueOn (Y : Fin n → Operator) : Matrix n → Prop
  | .eqn p q => DeviceEq (eval Y p) (eval Y q)
  | .neg p => ¬ TrueOn Y p
  | .both p q => TrueOn Y p ∧ TrueOn Y q
  | .either p q => TrueOn Y p ∨ TrueOn Y q

def SomeOn (d : Term) (p : Matrix n) : Prop :=
  ∃ Y : Fin n → Operator, (∀ i, InImage d (Y i)) ∧ TrueOn Y p

def AllOn (d : Term) (p : Matrix n) : Prop :=
  ∀ Y : Fin n → Operator, (∀ i, InImage d (Y i)) → TrueOn Y p

theorem term_transport {X : V → Term} {Y : V → Operator}
    (h : ∀ i, DeviceEq (encode d (X i)) (Y i)) (p : SheetExpr V) :
    DeviceEq (encode d (interpret d X p)) (eval Y p) := by
  induction p with
  | var i => exact h i
  | zero => exact encode_zero _
  | pair _ _ hp hq =>
    exact device_equivalence.trans (encode_join _ _ _)
      (devices_compatible (encode_joint _ _) hp hq).1
  | bar _ hp =>
    exact device_equivalence.trans (encode_reverse _ _)
      (devices_compatible (encode_joint _ _) hp hp).2.1
  | prod _ _ hp hq =>
    exact device_equivalence.trans (encode_product _ _ _)
      (devices_compatible (encode_joint _ _) hp hq).2.2

theorem equation_transport (hd : ¬ d ≃ₛ c) {X : V → Term} {Y : V → Operator}
    (h : ∀ i, DeviceEq (encode d (X i)) (Y i)) (p q : SheetExpr V) :
    interpret d X p ≃ₛ interpret d X q ↔ DeviceEq (eval Y p) (eval Y q) := by
  have hp := term_transport h p
  have hq := term_transport h q
  constructor
  · intro e
    exact device_equivalence.trans (device_equivalence.symm hp)
      (device_equivalence.trans ((encode_eq_iff hd _ _).mpr e) hq)
  · intro e
    exact (encode_eq_iff hd _ _).mp
      (device_equivalence.trans hp (device_equivalence.trans e (device_equivalence.symm hq)))

theorem matrix_transport (hd : ¬ d ≃ₛ c) {X : Fin n → Term} {Y : Fin n → Operator}
    (h : ∀ i, DeviceEq (encode d (X i)) (Y i)) (p : Matrix n) :
    Holds d X p ↔ TrueOn Y p := by
  induction p with
  | eqn p q => exact equation_transport hd h p q
  | neg _ hp => exact not_congr hp
  | both _ _ hp hq => exact and_congr hp hq
  | either _ _ hp hq => exact or_congr hp hq

/-- Lift each variable once, including the empty tuple. -/
theorem lift_assignment {Y : Fin n → Operator} (h : ∀ i, InImage d (Y i)) :
    ∃ X : Fin n → Term, ∀ i, DeviceEq (encode d (X i)) (Y i) := by
  induction n with
  | zero => exact ⟨fun _ => c, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := (image_iff _ _).mp (h ⟨0, Nat.zero_lt_succ n⟩)
    obtain ⟨X, hX⟩ := ih (Y := fun i => Y i.succ) (fun i => h i.succ)
    let whole : Fin (n + 1) → Term
      | ⟨0, _⟩ => x
      | ⟨j + 1, hj⟩ => X ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    refine ⟨whole, ?_⟩
    rintro ⟨i, hi⟩
    cases i with
    | zero => exact hx
    | succ j => exact hX ⟨j, Nat.lt_of_succ_lt_succ hi⟩

theorem some_transport (hd : ¬ d ≃ₛ c) (p : Matrix n) :
    SomeAt d p ↔ SomeOn d p := by
  constructor
  · rintro ⟨X, ok⟩
    exact ⟨fun i => encode d (X i), fun _ => encode_mem _ _,
      (matrix_transport hd (X := X) (Y := fun i => encode d (X i))
        (fun _ => device_equivalence.refl _) p).mp ok⟩
  · rintro ⟨Y, mem, ok⟩
    obtain ⟨X, h⟩ := lift_assignment mem
    exact ⟨X, (matrix_transport hd h p).mpr ok⟩

theorem all_transport (hd : ¬ d ≃ₛ c) (p : Matrix n) :
    AllAt d p ↔ AllOn d p := by
  constructor
  · intro all Y mem
    obtain ⟨X, h⟩ := lift_assignment mem
    exact (matrix_transport hd h p).mp (all X)
  · intro all X
    exact (matrix_transport hd (X := X) (Y := fun i => encode d (X i))
      (fun _ => device_equivalence.refl _) p).mpr
      (all (fun i => encode d (X i)) (fun _ => encode_mem _ _))

end Splitting.Actions.Interpret
