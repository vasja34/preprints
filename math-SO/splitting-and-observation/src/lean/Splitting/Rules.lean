import Std

/-! A nonempty syntax. There is no value for the empty word. -/
namespace Splitting

inductive Term where
  | a | b | c
  | join (x y : Term)

open Term
infixl:65 " ◇ " => Term.join

/-- Exactly the reversible structural rules, closed under one-hole substitution. -/
inductive Eqv : Term → Term → Prop where
  | refl (x) : Eqv x x
  | symm {x y} : Eqv x y → Eqv y x
  | trans {x y z} : Eqv x y → Eqv y z → Eqv x z
  | pair {x y z t} : Eqv x y → Eqv z t → Eqv (x ◇ z) (y ◇ t)
  | swap (x y) : Eqv (x ◇ y) (y ◇ x)
  | assoc (x y z) : Eqv ((x ◇ y) ◇ z) (x ◇ (y ◇ z))
  | splitA : Eqv a (a ◇ c)
  | splitB : Eqv b (b ◇ c)
  | splitC : Eqv c (a ◇ b)

infix:50 " ≃ₛ " => Eqv

theorem cc : c ◇ c ≃ₛ c :=
  ((Eqv.pair Eqv.splitC (.refl c)).trans (.assoc a b c)).trans
    ((Eqv.pair (.refl a) Eqv.splitB.symm).trans Eqv.splitC.symm)

theorem neutral (x : Term) : x ◇ c ≃ₛ x := by
  induction x with
  | a => exact Eqv.splitA.symm
  | b => exact Eqv.splitB.symm
  | c => exact cc
  | join u v _ hv => exact (Eqv.assoc u v c).trans (.pair (.refl u) hv)

/-- Structural transitivity, used by calculational proofs. -/
instance eqvTrans : Trans Eqv Eqv Eqv := ⟨Eqv.trans⟩

/-- A nonempty stroke and its extensions. Only the comparison module counts them. -/
inductive Run where
  | tip
  | more (r : Run)
  deriving DecidableEq

open Run
inductive Form where
  | mid | pos (row : Run) | neg (row : Run)
  deriving DecidableEq

open Form

def up : Form → Form
  | mid => pos tip
  | pos n => pos (more n)
  | neg tip => mid
  | neg (more n) => neg n

def down : Form → Form
  | mid => neg tip
  | neg n => neg (more n)
  | pos tip => mid
  | pos (more n) => pos n

theorem cancel_up (s : Form) : down (up s) = s := by
  cases s with
  | neg n => cases n <;> rfl
  | _ => rfl

theorem cancel_down (s : Form) : up (down s) = s := by
  cases s with
  | pos n => cases n <;> rfl
  | _ => rfl

/-- Read every occurrence once, left subtree before right subtree. -/
def feed : Term → Form → Form
  | a, s => up s
  | b, s => down s
  | c, s => s
  | x ◇ y, s => feed y (feed x s)

def normal (x : Term) : Form := feed x mid

theorem feed_up (x : Term) (s : Form) : feed x (up s) = up (feed x s) := by
  induction x generalizing s with
  | b => exact (cancel_up s).trans (cancel_down s).symm
  | join x y hx hy => simp only [feed, hx, hy]
  | _ => rfl

theorem feed_down (x : Term) (s : Form) : feed x (down s) = down (feed x s) := by
  rw [← cancel_up (feed x (down s)), ← feed_up, cancel_down]

theorem feed_swap (x y : Term) (s : Form) : feed y (feed x s) = feed x (feed y s) := by
  induction x generalizing s with
  | a => exact feed_up y s
  | b => exact feed_down y s
  | c => rfl
  | join u v hu hv => simp only [feed, hv, hu]

theorem invariant {x y : Term} (h : x ≃ₛ y) (s : Form) : feed x s = feed y s := by
  induction h generalizing s with
  | refl => rfl
  | symm _ ih => exact (ih s).symm
  | trans _ _ ih jh => exact (ih s).trans (jh s)
  | pair _ _ ih jh => simp only [feed, ih, jh]
  | swap x y => exact feed_swap x y s
  | assoc => rfl
  | splitA => rfl
  | splitB => rfl
  | splitC => exact (cancel_up s).symm

def runOf (t : Term) : Run → Term
  | tip => t
  | more n => runOf t n ◇ t

def showForm : Form → Term
  | mid => c
  | pos n => runOf a n
  | neg n => runOf b n

theorem add_a (s : Form) : showForm s ◇ a ≃ₛ showForm (up s) := by
  cases s with
  | mid => exact (Eqv.swap c a).trans (neutral a)
  | pos n => exact .refl _
  | neg n =>
    cases n with
    | tip => exact (Eqv.swap b a).trans Eqv.splitC.symm
    | more n =>
      exact (Eqv.assoc (runOf b n) b a).trans
        ((Eqv.pair (.refl _) ((Eqv.swap b a).trans Eqv.splitC.symm)).trans (neutral _))

theorem add_b (s : Form) : showForm s ◇ b ≃ₛ showForm (down s) := by
  cases s with
  | mid => exact (Eqv.swap c b).trans (neutral b)
  | neg n => exact .refl _
  | pos n =>
    cases n with
    | tip => exact Eqv.splitC.symm
    | more n =>
      exact (Eqv.assoc (runOf a n) a b).trans
        ((Eqv.pair (.refl _) Eqv.splitC.symm).trans (neutral _))

theorem append_form (x : Term) (s : Form) : showForm s ◇ x ≃ₛ showForm (feed x s) := by
  induction x generalizing s with
  | a => exact add_a s
  | b => exact add_b s
  | c => exact neutral _
  | join x y hx hy =>
    exact (Eqv.assoc _ x y).symm.trans ((Eqv.pair (hx s) (.refl _)).trans (hy _))

theorem reduces (x : Term) : x ≃ₛ showForm (normal x) :=
  (neutral x).symm.trans ((Eqv.swap x c).trans (append_form x mid))

theorem normal_show (s : Form) : normal (showForm s) = s := by
  cases s with
  | mid => rfl
  | pos n =>
    induction n with
    | tip => rfl
    | more n ih => exact congrArg up ih
  | neg n =>
    induction n with
    | tip => rfl
    | more n ih => exact congrArg down ih

theorem normal_iff (x y : Term) : x ≃ₛ y ↔ normal x = normal y := by
  refine ⟨fun h => invariant h mid, fun h => ?_⟩
  exact (reduces x).trans (h ▸ (reduces y).symm : showForm (normal x) ≃ₛ y)

theorem unique_form (x : Term) (s : Form) : x ≃ₛ showForm s ↔ normal x = s := by
  rw [normal_iff, normal_show]

/-- The control sheet changes both the labels and the possible replacements. -/
inductive Plain where
  | piece
  | join (x y : Plain)

inductive PlainEq : Plain → Plain → Prop where
  | refl (x) : PlainEq x x
  | symm {x y} : PlainEq x y → PlainEq y x
  | trans {x y z} : PlainEq x y → PlainEq y z → PlainEq x z
  | pair {x y z t} : PlainEq x y → PlainEq z t → PlainEq (.join x z) (.join y t)
  | double : PlainEq .piece (.join .piece .piece)

theorem one_class (x : Plain) : PlainEq x .piece := by
  induction x with
  | piece => exact .refl _
  | join _ _ hx hy => exact (PlainEq.pair hx hy).trans PlainEq.double.symm

theorem distinct_letters : ¬ a ≃ₛ b ∧ ¬ a ≃ₛ a ◇ a ∧ ¬ a ≃ₛ c := by
  simp only [normal_iff]
  decide

end Splitting
