import Observations.Spelling

/-! A common syntax for different menus. Shifts are written in expanded
letters. The permission on a shift cannot affect the choice of factors. -/
namespace Observations

inductive Query (α : Type) where
  | top
  | neg (q : Query α)
  | both (q r : Query α)
  | move (d : Nat) (w : List α) (q : Query α)
  | parts (q r : Query α)

variable {α : Type}

def Yes (M : Menu α) (m : Nat) : Query α → Obj α → Prop
  | .top, _ => True
  | .neg q, x => ¬Yes M m q x
  | .both q r, x => Yes M m q x ∧ Yes M m r x
  | .move d w q, x => Yes M m q (shift x d w)
  | .parts q r, x => ∃ a b, Same M m (plus a b) x ∧ Yes M m q a ∧ Yes M m r b

inductive Allowed (P : α → Prop) : Nat → Nat → Query α → Prop where
  | top : Allowed P 1 0 .top
  | neg {k t q} : Allowed P k t q → Allowed P k t (.neg q)
  | both {k t q r} : Allowed P k t q → Allowed P k t r → Allowed P k t (.both q r)
  | move {k t q} (d : Nat) (w : List α) : (∀ a ∈ w, P a) → Allowed P k t q →
      Allowed P k t (.move d w q)
  | parts {a b t q r} : Allowed P a t q → Allowed P b t r →
      Allowed P (a+b) (t+1) (.parts q r)
  | raise {a b t u q} : Allowed P a t q → a ≤ b → t ≤ u → Allowed P b u q

def Separates (M : Menu α) (m : Nat) (P : α → Prop) (k t : Nat) (x y : Obj α) :=
  ∃ q, Allowed P k t q ∧ Yes M m q x ∧ ¬Yes M m q y

def AnySide {α : Type} (_a : α) : Prop := True

def Reach (M : Menu α) (P : α → Prop) (x : Obj α) :=
  ∃ w : List α, (∀ a ∈ w, P a) ∧ Home M (x.side ++ w)

variable {P : α → Prop} {M : Menu α} {k t m : Nat} {q : Query α} {x y : Obj α}

theorem leaf_positive (p : Allowed P k t q) : 0 < k := by
  induction p <;> omega

theorem unrestrict (p : Allowed P k t q) : Allowed AnySide k t q := by
  induction p with
  | top => exact .top
  | neg _ a => exact .neg a
  | both _ _ a b => exact .both a b
  | move d w _ _ a => exact .move d w (fun _ _ => trivial) a
  | parts _ _ a b => exact .parts a b
  | raise _ i j a => exact .raise a i j

theorem respects (q : Query α) (e : Same M m x y) : Yes M m q x ↔ Yes M m q y := by
  induction q generalizing x y with
  | top => exact Iff.rfl
  | neg _ ih => exact not_congr (ih e)
  | both _ _ i j => exact and_congr (i e) (j e)
  | move d w _ ih => exact ih (same_shift e d w)
  | parts q r _ _ =>
    constructor
    · rintro ⟨a,b,f,p⟩
      exact ⟨a,b,same_trans f e,p⟩
    · rintro ⟨a,b,f,p⟩
      exact ⟨a,b,same_trans f (same_symm e),p⟩

theorem reverse_question (h : Separates M m P k t x y) : Separates M m P k t y x := by
  obtain ⟨q,p,hx,hy⟩ := h
  exact ⟨.neg q,.neg p,hy,fun hn => hn hx⟩

theorem genuine_difference (h : Separates M m P k t x y) : ¬Same M m x y := by
  obtain ⟨q,_,a,b⟩ := h
  exact fun e => b ((respects q e).mp a)

theorem one_leaf (p : Allowed P k t q) (h : k ≤ 1) (x y : Obj α) :
    Yes M m q x ↔ Yes M m q y := by
  induction p generalizing x y with
  | top => exact Iff.rfl
  | neg _ i => exact not_congr (i h x y)
  | both _ _ i j => exact and_congr (i h x y) (j h x y)
  | move _ _ _ _ i => exact i h _ _
  | parts a b _ _ => have := leaf_positive a; have := leaf_positive b; omega
  | raise _ _ _ i => exact i (by omega) _ _

theorem parts_long {i j : Nat} {r : Query α} (hi : 0 < i) (hj : 0 < j)
    (hu : ∀ x, Yes M m q x ↔ Long m i x)
    (hv : ∀ x, Yes M m r x ↔ Long m j x) (x : Obj α) :
    Yes M m (.parts q r) x ↔ Long m (i+j) x := by
  constructor
  · rintro ⟨a,b,e,l,r'⟩
    have h1 := (hu a).mp l
    have h2 := (hv b).mp r'
    by_cases h : m ≤ x.level
    · exact .inl h
    have eq := e.1
    have sz := same_size (same_symm e) (by omega)
    rw [plus_size] at sz
    change a.level + b.level = x.level at eq
    unfold Long at h1 h2
    exact .inr (by omega)
  · intro h
    obtain ⟨y,e,f⟩ := (has_length (M:=M)).mp h
    obtain ⟨a,b,eq,l,r'⟩ := literal_cut (x:=y) hi (by omega : 0 < size y-i) (by omega)
    rw [← eq] at e
    exact ⟨a,b,e,(hu a).mpr (.inr (by omega)),(hv b).mpr (.inr (by omega))⟩

theorem parts_length {i j : Nat} {r : Query α} (hi : 0 < i) (hj : 0 < j)
    (hu : ∀ x, Yes M m q x ↔ Spells M m i x)
    (hv : ∀ x, Yes M m r x ↔ Spells M m j x) (x : Obj α) :
    Yes M m (.parts q r) x ↔ Spells M m (i+j) x := by
  constructor
  · rintro ⟨a,b,e,l,r'⟩
    obtain ⟨u,f,sz⟩ := (hu a).mp l
    obtain ⟨v,g,sz'⟩ := (hv b).mp r'
    exact ⟨plus u v,same_trans (transfer_pair f g) e,by rw [plus_size,sz,sz']⟩
  · rintro ⟨y,e,f⟩
    obtain ⟨a,b,eq,l,r'⟩ := literal_cut hi hj f
    rw [← eq] at e
    exact ⟨a,b,e,(hu a).mpr ⟨a,same_refl _,l⟩,(hv b).mpr ⟨b,same_refl _,r'⟩⟩

end Observations
