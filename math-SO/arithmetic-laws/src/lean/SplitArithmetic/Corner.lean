import SplitArithmetic.Actions

/-! A multiplication is a function on classes. The choices of substitutions
are quantified inside the property, independently at each multiplier. -/
namespace SplitArithmetic
abbrev ProductLaw := Plane → Plane → Plane

def cell (z : Plane) (x y : Plane) : Plane :=
  (x.1*y.1*z.1 + x.1*y.2 + x.2*y.1, x.1*y.1*z.2 + x.2*y.2)

def byClass (z x : Plane) : Op := ⟨x.1*z.1+x.2, x.1, x.1*z.2, x.2⟩

structure Distributes (μ : ProductLaw) : Prop where
  first : ∀ y x w, μ (x+w) y = μ x y + μ w y
  second : ∀ x y w, μ x (y+w) = μ x y + μ x w

structure Law {ι : Type} [Fintype ι] (P : ArrayZ ι) (q : Label ι)
    (μ : ProductLaw) : Prop where
  left : ∀ x, μ up x = x
  rightUnit : ∀ x, μ x up = x
  fixedLeft : ∀ x, Strict P q (μ x)
  fixedRight : ∀ y, Strict P q (fun x => μ x y)

theorem corner_value (z : Plane) : cell z west west = z := by
  ext <;> simp [cell, west]

theorem corner_identity (z x : Plane) : cell z up x = x := by
  ext <;> simp [cell, up]

theorem corner_exchange (z x y : Plane) : cell z x y = cell z y x := by
  ext <;> simp only [cell] <;> ring

theorem corner_associative (z x y t : Plane) :
    cell z (cell z x y) t = cell z x (cell z y t) := by
  ext <;> simp only [cell] <;> ring

theorem corner_multiplier (z x : Plane) : cell z x = act (byClass z x) := by
  funext y
  ext <;> simp only [cell, byClass, act] <;> ring

theorem from_west (f : Plane → Plane) (a : ∀ x y, f (x+y) = f x + f y)
    (v : Plane) : f v = (-v.1) • f west + v.2 • f up := by
  have h : f west = (-1 : ℤ) • f right := by
    rw [from_images f a west]
    simp [west]
  rw [from_images f a v, h, smul_smul]
  simp

theorem dictated {μ : ProductLaw} (h : Distributes μ)
    (e : ∀ x, μ up x = x) (g : ∀ x, μ x up = x) : μ = cell (μ west west) := by
  funext x y
  have hy := from_west (μ west) (h.second west) y
  rw [g] at hy
  have hx := from_west (fun a => μ a y) (h.first y) x
  rw [hx, hy, e]
  ext <;> simp [west, cell] <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {P : ArrayZ ι} {q : Label ι} {m : ℤ} {μ : ProductLaw}

theorem distribution (s : Sheet P) (c : Chart P q) (h : Law P q μ) :
    Distributes μ :=
  ⟨fun y => (h.fixedRight y).additive s c, fun x => (h.fixedLeft x).additive s c⟩

theorem admissible_cell (s : Sheet P) (d : Frame P q m) {z : Plane} (h : level m z) :
    Law P q (cell z) := by
  have ok (x : Plane) : Strict P q (cell z x) := by
    rw [corner_multiplier, action_test s d]
    exact dvd_mul_of_dvd_right h _
  refine ⟨corner_identity z, fun x => (corner_exchange z x up).trans (corner_identity z x), ok, ?_⟩
  intro y
  rw [show (fun x => cell z x y) = cell z y from funext (fun x => corner_exchange z x y)]
  exact ok y

theorem law_description (s : Sheet P) (c : Chart P q) (h : mark P q west) :
    Law P q μ ↔ mark P q (μ west west) ∧ μ = cell (μ west west) := by
  constructor
  · intro f
    exact ⟨preserves_mark s c (f.fixedLeft west) west h,
      dictated (distribution s c f) f.left f.rightUnit⟩
  rintro ⟨a, b⟩
  obtain ⟨_, d, _⟩ := origin c h
  exact b.symm ▸ admissible_cell s d ((d.stationary _).mp a)

theorem last_cell (s : Sheet P) (c : Chart P q) (h : mark P q west) (z : Plane) :
    (∃! μ, Law P q μ ∧ μ west west = z) ↔ mark P q z := by
  constructor
  · rintro ⟨μ, ⟨g, rfl⟩, _⟩
    exact ((law_description s c h).mp g).1
  intro a
  obtain ⟨_, d, _⟩ := origin c h
  refine ⟨cell z, ⟨admissible_cell s d ((d.stationary _).mp a), corner_value z⟩, ?_⟩
  intro μ f
  exact ((law_description s c h).mp f.1).2.trans (congrArg cell f.2)

theorem answer_on_bags (s : Sheet P) (c : Chart P q)
    {a z} (ba : Bag a) (bz : Bag z) (wa : q a = west) (ha : trays P a) :
    (∃! μ, Law P q μ ∧ μ (q a) (q a) = q z) ↔ trays P z := by
  rw [wa, last_cell s c (wa ▸ (tray_test s c a ba).mp ha), tray_test s c z bz]

theorem forced_laws (s : Sheet P) (c : Chart P q) (g : Law P q μ) :
    (∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z)) := by
  rw [dictated (distribution s c g) g.left g.rightUnit]
  exact ⟨corner_exchange _, corner_associative _⟩

end SplitArithmetic
