module

public import HiddenBoxes.Rank

@[expose] public section
noncomputable section
namespace HiddenBoxes


abbrev Table := ℝ → ℝ → ℝ → ℝ

/-- Endpoints are given in sixteenths, including 0 and 16. -/
structure Span where
  a : ℝ
  b : ℝ
  left : 0 ≤ a
  ord : a ≤ b
  right : b ≤ 16

def width (i : Span) := i.b - i.a
def ends (i : Span) : ℝ := if i.b = 16 then 1 else 2

def box (f : Table) (i j k : Span) : ℝ :=
  ((f i.b j.b k.b - f i.a j.b k.b) - (f i.b j.a k.b - f i.a j.a k.b)) -
  ((f i.b j.b k.a - f i.a j.b k.a) - (f i.b j.a k.a - f i.a j.a k.a))

def increasing (f : Table) := ∀ i j k, 0 ≤ box f i j k

def admissible (x : ℝ) := 0 ≤ x ∧ x ≤ 16

theorem sixteen : admissible 16 := by norm_num [admissible]

def agrees (f g : Table) :=
  ∀ x y z, admissible x → admissible y → admissible z →
    x = 16 ∨ y = 16 ∨ z = 16 → f x y z = g x y z

def close (f g : Table) (a : ℝ) :=
  ∀ x y z, admissible x → admissible y → admissible z → |f x y z-g x y z| ≤ a

theorem lower_in_range (i : Span) : admissible i.a := ⟨i.left,i.ord.trans i.right⟩
theorem upper_in_range (i : Span) : admissible i.b := ⟨i.left.trans i.ord,i.right⟩

theorem width_pos (i : Span) : 0 ≤ width i := sub_nonneg.mpr i.ord
theorem ends_pos (i : Span) : 0 < ends i := by unfold ends; split <;> norm_num

theorem single_bound (i : Span) (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ x, admissible x → |f x| ≤ a) (he : f 16 = 0) :
    |f i.b - f i.a| ≤ a * ends i := by
  unfold ends
  split
  next h => simpa [h, he] using hf i.a (lower_in_range i)
  next => linarith [abs_sub (f i.b) (f i.a),hf i.a (lower_in_range i),hf i.b (upper_in_range i)]

theorem fraction_box (f g : Table) (i j k : Span) (a : ℝ)
    (h : close f g a) (e : agrees f g) (hg : increasing g) :
    -box f i j k ≤ a * ends i * ends j * ends k := by
  let d : Table := fun x y z => f x y z-g x y z
  let p := fun y z => d i.b y z-d i.a y z
  let q := fun z => p j.b z-p j.a z
  have a1 (y z) (hy : admissible y) (hz : admissible z) : |p y z| ≤ a*ends i :=
    single_bound i (fun x => d x y z) a
      (fun x hx => h x y z hx hy hz) (sub_eq_zero.mpr (e _ _ _ sixteen hy hz (Or.inl rfl)))
  have a2 (z) (hz : admissible z) : |q z| ≤ a*ends i*ends j := by
    apply single_bound j (fun y => p y z) _ (fun y hy => a1 y z hy hz)
    simp only [p,d,e _ 16 _ (upper_in_range i) sixteen hz (Or.inr (Or.inl rfl)),
      e _ 16 _ (lower_in_range i) sixteen hz (Or.inr (Or.inl rfl)),sub_self]
  have a3 := single_bound k q _ a2 (by
    have he (x y) (hx : admissible x) (hy : admissible y) : d x y 16 = 0 :=
      sub_eq_zero.mpr (e x y 16 hx hy sixteen (Or.inr (Or.inr rfl)))
    simp only [q,p,he _ _ (upper_in_range i) (upper_in_range j),
      he _ _ (lower_in_range i) (upper_in_range j),he _ _ (upper_in_range i) (lower_in_range j),
      he _ _ (lower_in_range i) (lower_in_range j),sub_self])
  have eq : q k.b-q k.a = box f i j k - box g i j k := by
    unfold q p d box
    ring
  rw [eq] at a3
  linarith [(abs_le.mp a3).1, hg i j k]

theorem box_separable (p q r : ℝ → ℝ) (i j k : Span) :
    box (fun x y z => p x*q y*r z) i j k =
      (p i.b-p i.a)*(q j.b-q j.a)*(r k.b-r k.a) := by
  unfold box
  ring

/-- A bound between two grid corners needs only one three-coordinate modulus
for each function. Monotonicity pairs opposite endpoints. -/
theorem grid_interval (l s u L S U z n : ℝ)
    (a : l ≤ s) (b : s ≤ u) (c : L ≤ S) (d : S ≤ U)
    (e : u - l ≤ 3/n) (f : U - L ≤ 3/n)
    (lo : |l-L| ≤ z) : |s-S| ≤ z + 3/n := by
  rw [abs_le] at lo ⊢
  constructor <;> linarith

end HiddenBoxes
