module

public import FlagResolution.Ideal

/-! # Row realizations and cyclic changes of the labels -/

@[expose] public section
noncomputable section
namespace FlagResolution.Window
open Scores

def realizes (K : Type) [Field K] (h : ℝ) (d : ℕ) (D : Data) :=
  ∃ w : Draw, w.scalars = ⟨K,inferInstance⟩ ∧ w.dim = d ∧ Displays h w.read D

theorem basic (K : Type) [Field K] {h : ℝ} (hp : 0 < h) {k l : ℕ} (a : 0 < k)
    (b : l ≤ k) {u : ℝ} (q : 0 ≤ u) (t : u ≤ 1/2) (e : (l:ℝ)/(2*k) = 1/2-u) :
    realizes K h (2*k) (regular u) := by
  let S : Finset ℝ := {h}
  let j : S := ⟨h,by simp [S]⟩
  have pos : ∀ x ∈ S, 0 < x := by simpa [S]
  obtain ⟨v,zero,d⟩ := Cells.marks pos (fun _ => l) antitone_const a (fun _ => b)
  refine ⟨Poly.draw K (Nat.mul_pos (by decide : 0 < 2) a) (paired v),rfl,
    Poly.draw_dim _ _ _,?_⟩
  simp_rw [show (Poly.draw K (Nat.mul_pos (by decide : 0 < 2) a) (paired v)).read =
    clipped (paired v).frac from funext (Poly.read _ _ _)]
  apply polynomial q t
  intro i
  have m := d j
  cases i with
  | low =>
    change (paired v).frac (-j.val) = 1/2+u
    rw [m.2,e]
    ring
  | mid => exact zero
  | high => exact m.1.trans e

def rotate (w : Draw) : Draw where
  K := w.K
  V := w.V
  pos := w.pos
  A := w.B
  B := w.C
  C := w.A

theorem rotate_read (w : Draw) (a b c : ℝ) :
    (rotate w).read (.T c a b) = w.read (.T b c a) := by
  have e : (rotate w).cut (.T c a b) = w.cut (.T b c a) := by
    change w.A.atCut c ⊓ (w.B.atCut a ⊓ w.C.atCut b) = _
    rw [← inf_assoc,inf_comm]
    rfl
  exact congrArg (fun V : Submodule w.K w.V => ((Module.finrank w.K V:ℤ):ℝ)/w.dim) e

def Data.turn (D : Data) : Data := ⟨D.rise,D.allLow,D.mb,D.mc,D.ma⟩

theorem turn_ok {h : ℝ} {w : Draw} {D : Data} (e : Displays h w.read D) :
    Displays h (rotate w).read D.turn := by
  have p (a b : ℝ) : (rotate w).read (.AB a b) = w.read (.CB b a) := by
    have t : (rotate w).cut (.AB a b) = w.cut (.CB b a) :=
      inf_comm (w.B.atCut a) (w.C.atCut b)
    exact congrArg (fun V : Submodule w.K w.V => ((Module.finrank w.K V:ℤ):ℝ)/w.dim) t
  have q (a b : ℝ) : (rotate w).read (.CB a b) = w.read (.CA b a) := by
    have t : (rotate w).cut (.CB a b) = w.cut (.CA b a) :=
      inf_comm (w.A.atCut a) (w.C.atCut b)
    exact congrArg (fun V : Submodule w.K w.V => ((Module.finrank w.K V:ℤ):ℝ)/w.dim) t
  refine ⟨e.B,e.C,e.A,?_,e.AB,?_,?_⟩
  · intro i j
    rw [p,e.CB]
    cases i <;> cases j <;> rfl
  · intro i j
    rw [q,e.CA]
    cases i <;> cases j <;> rfl
  intro i j k
  rw [rotate_read,e.T]
  cases i <;> cases j <;> cases k <;> rfl

theorem realizes.turn {K : Type} [Field K] {h : ℝ} {d : ℕ} {D : Data} (e : realizes K h d D) :
    realizes K h d D.turn := by
  obtain ⟨w,k,rfl,v⟩ := e
  exact ⟨rotate w,k,rfl,turn_ok v⟩

end FlagResolution.Window
