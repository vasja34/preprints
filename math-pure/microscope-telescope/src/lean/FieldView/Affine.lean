module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Evaluation of a single random affine word, including lines of zero slope. -/
namespace FieldView
noncomputable section
variable {K : Type*} [Field K]

def readAt (x : K) (w : K × K) := w.1*x + w.2

def lineThrough (x y u v : K) : K × K :=
  ((v-u)/(y-x), u - (v-u)/(y-x)*x)

theorem through (x y u v : K) (h : x ≠ y) :
    (readAt x (lineThrough x y u v), readAt y (lineThrough x y u v)) = (u,v) := by
  have d : y-x ≠ 0 := sub_ne_zero.mpr h.symm
  unfold readAt lineThrough
  apply Prod.ext
  · dsimp
    ring
  · dsimp
    field_simp
    ring

theorem recover (x y : K) (h : x ≠ y) (w : K × K) :
    lineThrough x y (readAt x w) (readAt y w) = w := by
  have d : y-x ≠ 0 := sub_ne_zero.mpr h.symm
  unfold readAt lineThrough
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

def pairChart (x y : K) (h : x ≠ y) : (K × K) ≃ (K × K) where
  toFun w := (readAt x w, readAt y w)
  invFun u := lineThrough x y u.1 u.2
  left_inv := recover x y h
  right_inv u := through x y u.1 u.2 h

theorem third_forced (x y z : K) (h : x ≠ y) (w : K × K) :
    readAt z w = readAt z (lineThrough x y (readAt x w) (readAt y w)) := by
  rw [recover x y h]

end
end FieldView
