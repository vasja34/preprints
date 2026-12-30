import Mathlib.Data.Fintype.Card

namespace Sliding
variable {A B : Type} (q : A → A → A → B)

/-- sec:object|One reply at the specified address of an open word -/
def ask (x : ℕ → A) (i : ℕ) := q (x i) (x (i+1)) (x (i+2))

/-- sec:object|Only the first n reports and n plus two letters are used -/
def Fits (y : ℕ → B) (n : ℕ) (x : ℕ → A) := ∀ i < n, ask q x i = y i

/-- thm:local|A word realizes the indicated consecutive replies at their actual addresses -/
def Block (y : ℕ → B) (i n : ℕ) := ∃ x, ∀ j, i ≤ j → j < i+n → ask q x j = y j

/-- thm:pair|Equality of two consecutive answers forces equality of letter two -/
def Fixes := ∀ a b c d e f g h, q a b c = q e f g → q b c d = q f g h → b = f

/-- thm:pair|The first letter of one realization can replace that of any other -/
def Swap := ∀ a b c d e f g h, q a b c = q e f g → q b c d = q f g h →
    q a f g = q e f g

/-- thm:pair|The rectangular condition includes a fixed second coordinate -/
def Rect := Fixes q ∧ Swap q

/-- thm:local|The first letter can be moved within an equal pair at any address -/
theorem splice (s : Swap q) {x z : ℕ → A} {y : ℕ → B} {i : ℕ}
    (u : ask q x i = y i) (v : ask q x (i+1) = y (i+1))
    (a : ask q z i = y i) (b : ask q z (i+1) = y (i+1)) :
    q (x i) (z (i+1)) (z (i+2)) = y i :=
  (s _ _ _ _ _ _ _ _ (u.trans a.symm) (v.trans b.symm)).trans a

/-- thm:local|Unique interior on any interval, in zero-based coordinates -/
theorem interior (s : Fixes q) {x z : ℕ → A} {y : ℕ → B} {n : ℕ}
    (u : Fits q y n x) (v : Fits q y n z) (i : ℕ) (h : i+1 < n) :
    x (i+1) = z (i+1) :=
  s _ _ _ _ _ _ _ _ ((u i (by omega)).trans (v i (by omega)).symm)
    ((u (i+1) h).trans (v (i+1) h).symm)

/-- sec:target|A target descends to the attained reports exactly when it agrees on each fibre -/
theorem report_test {X Y Z : Type} (D : X → Y) (T : X → Z) :
    (∀ a b, D a = D b → T a = T b) ↔
    ∃ g : Set.range D → Z, ∀ a, g ⟨D a,a,rfl⟩ = T a := by
  constructor
  · intro h
    exact ⟨fun d => T (Classical.choose d.property), fun a =>
      h _ a (Classical.choose_spec (show ∃ b, D b = D a from ⟨a,rfl⟩))⟩
  · rintro ⟨g,e⟩ a b h
    exact (e a).symm.trans ((congrArg g (Subtype.ext h)).trans (e b))

end Sliding
