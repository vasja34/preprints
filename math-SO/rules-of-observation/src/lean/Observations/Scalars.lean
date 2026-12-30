import Std

/-! Scalar comparison with the whole additive action. The hypotheses
specify the projection and the maps out of a marked cyclic summand. -/
namespace Observations.Scalars

structure GroupLaw (U : Type) where
  plus : U → U → U
  zero : U
  opposite : U → U
  left_id : ∀ x, plus zero x = x
  commute : ∀ x y, plus x y = plus y x
  assoc : ∀ x y z, plus (plus x y) z = plus x (plus y z)
  inverse : ∀ x, plus (opposite x) x = zero

variable {U : Type} (G : GroupLaw U)

def Additive (f : U → U) := ∀ x y, f (G.plus x y) = G.plus (f x) (f y)
def Central (f : U → U) :=
  Additive G f ∧ ∀ g, Additive G g → ∀ x, f (g x) = g (f x)

def stretch : Nat → U → U
  | 0, _ => G.zero
  | n+1, x => G.plus (stretch n x) x

def scale : Int → U → U
  | .ofNat n, x => stretch G n x
  | .negSucc n, x => G.opposite (stretch G (n+1) x)

def Summand (v : U) :=
  (∃ e, Additive G e ∧ e v = v ∧ ∀ x, ∃ n : Int, e x = scale G n v) ∧
  (∀ x, ∃ f, Additive G f ∧ f v = x)

theorem subtract (x y : U) : G.plus (G.opposite x) (G.plus x y) = y := by
  rw [← G.assoc,G.inverse,G.left_id]

theorem cancel {x y z : U} (h : G.plus x y = G.plus x z) : y=z :=
  (subtract G x y).symm.trans ((congrArg (G.plus (G.opposite x)) h).trans (subtract G _ _))

theorem opposite_unique {x y : U} (h : G.plus y x = G.zero) : y = G.opposite x := by
  apply cancel G (x:=x)
  rw [G.commute x y,h,G.commute,G.inverse]

theorem interchange (x y z w : U) :
    G.plus (G.plus x y) (G.plus z w) = G.plus (G.plus x z) (G.plus y w) := by
  rw [G.assoc,← G.assoc y,G.commute y z,G.assoc z y,← G.assoc]

theorem opposite_add : Additive G G.opposite := by
  intro x y
  symm
  apply opposite_unique
  rw [interchange,G.inverse,G.inverse,G.left_id]

theorem stretch_add (n : Nat) : Additive G (stretch G n) := by
  intro x y
  induction n with
  | zero => exact (G.left_id _).symm
  | succ n ih => rw [stretch,stretch,stretch,ih,interchange]

theorem scale_add (n : Int) : Additive G (scale G n) := by
  cases n with
  | ofNat n => exact stretch_add G n
  | negSucc n =>
    intro x y
    rw [scale,scale,scale,stretch_add G,opposite_add G]

variable {G} {f : U → U}

theorem sends_zero (a : Additive G f) : f G.zero = G.zero := by
  apply cancel G (x:=f G.zero)
  rw [← a,G.left_id,G.commute,G.left_id]

theorem sends_opposite (a : Additive G f) (x : U) : f (G.opposite x) = G.opposite (f x) :=
  opposite_unique G (by rw [← a,G.inverse,sends_zero a])

theorem sends_stretch (a : Additive G f) (k : Nat) (x : U) :
    f (stretch G k x) = stretch G k (f x) := by
  induction k with
  | zero => exact sends_zero a
  | succ k ih => rw [stretch,stretch,a,ih]

theorem sends_scale (a : Additive G f) (n : Int) (x : U) :
    f (scale G n x) = scale G n (f x) := by
  cases n with
  | ofNat k => exact sends_stretch a k _
  | negSucc k => rw [scale,scale,sends_opposite a,sends_stretch a]

theorem centre {v : U} (h : Summand G v) (f : U → U) :
    Central G f ↔ ∃ n : Int, f = scale G n := by
  constructor
  · obtain ⟨⟨e,b,u,w⟩,c⟩ := h
    intro k
    obtain ⟨n,g⟩ := w (f v)
    have fv := k.2 e b v
    rw [u,g] at fv
    refine ⟨n,?_⟩
    funext x
    obtain ⟨z,r,d⟩ := c x
    rw [← d,k.2 z r,fv,sends_scale r]
  rintro ⟨n,rfl⟩
  exact ⟨scale_add G n,fun _ b x => (sends_scale b n x).symm⟩

theorem detected {v : U} (h : Summand G v) (a b : Int) :
    scale G a = scale G b ↔ scale G a v = scale G b v := by
  refine ⟨fun g => congrFun g v,fun e => ?_⟩
  funext x
  obtain ⟨f,l,g⟩ := h.2 x
  rw [← g,← sends_scale l,← sends_scale l,e]

end Observations.Scalars
