module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

/-! # Bivariate distribution functions on a square

Functions are total. All laws and comparisons are restricted to the indicated domain.
The chord condition uses ordered abscissae so endpoints and zero lengths need no division.
-/

@[expose] public section

noncomputable section
namespace CommonBounds

abbrev Sheet := ℝ → ℝ → ℝ
def UnitPt (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
def Chord (f : ℝ → ℝ) (x y z : ℝ) : Prop :=
  (z - y) * f x + (y - x) * f z ≤ (z - x) * f y
def Bends (l r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, l ≤ x → x ≤ y → y ≤ z → z ≤ r → Chord f x y z
def Mass (F : Sheet) (x y s t : ℝ) : Prop :=
  F x t + F y s ≤ F x s + F y t
def Rect (l r : ℝ) (F : Sheet) : Prop :=
  ∀ ⦃x y s t⦄, l ≤ x → x ≤ y → y ≤ r → l ≤ s → s ≤ t → t ≤ r → Mass F x y s t
def Separate (l r : ℝ) (F : Sheet) : Prop :=
  (∀ ⦃u⦄, l ≤ u → u ≤ r → Bends l r (fun t => F t u)) ∧
  (∀ ⦃u⦄, l ≤ u → u ≤ r → Bends l r (F u))
def transposeSheet (F : Sheet) : Sheet := fun x y => F y x
def survivalTransform (F : Sheet) : Sheet := fun x y => x + y - 1 + F (1 - x) (1 - y)

structure Copula (F : Sheet) : Prop where
  zeroLeft : ∀ ⦃u⦄, UnitPt u → F 0 u = 0
  zeroRight : ∀ ⦃u⦄, UnitPt u → F u 0 = 0
  oneLeft : ∀ ⦃u⦄, UnitPt u → F 1 u = u
  oneRight : ∀ ⦃u⦄, UnitPt u → F u 1 = u
  rect : Rect 0 1 F

structure Shaped (F : Sheet) : Prop extends Copula F where
  bend : Separate 0 1 F

def BelowDiag (d : ℝ → ℝ) (F : Sheet) : Prop :=
  Copula F ∧ ∀ ⦃t⦄, UnitPt t → F t t ≤ d t
def Covers (P : Sheet → Prop) (B : Sheet) : Prop :=
  ∀ ⦃F⦄, P F → ∀ ⦃x y⦄, UnitPt x → UnitPt y → F x y ≤ B x y
def LeastBound (P : Sheet → Prop) (B : Sheet) : Prop :=
  Shaped B ∧ Covers P B ∧ ∀ ⦃D⦄, Shaped D → Covers P D →
    ∀ ⦃x y⦄, UnitPt x → UnitPt y → B x y ≤ D x y

variable {F : Sheet} {x y s t r : ℝ}

theorem zero_pt : UnitPt 0 := ⟨le_rfl, zero_le_one⟩
theorem one_pt : UnitPt 1 := ⟨zero_le_one, le_rfl⟩
theorem UnitPt.reflect (x' : UnitPt x) : UnitPt (1-x) :=
  ⟨sub_nonneg.mpr x'.2, sub_le_self _ x'.1⟩

theorem Copula.flip (C : Copula F) : Copula (transposeSheet F) where
  zeroLeft := C.zeroRight
  zeroRight := C.zeroLeft
  oneLeft := C.oneRight
  oneRight := C.oneLeft
  rect := by
    intro a b c d a0 ab b1 c0 cd d1
    unfold Mass transposeSheet
    rw [add_comm (F d a)]
    exact C.rect c0 cd d1 a0 ab b1

theorem Shaped.flip (C : Shaped F) : Shaped (transposeSheet F) :=
  ⟨C.toCopula.flip, C.bend.2, C.bend.1⟩

theorem Copula.mono_x (C : Copula F) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1)
    (hs : UnitPt s) : F x s ≤ F y s := by
  have h := C.rect x0 xy y1 le_rfl hs.1 hs.2
  unfold Mass at h
  rwa [C.zeroRight ⟨x0,xy.trans y1⟩, C.zeroRight ⟨x0.trans xy,y1⟩,
    add_zero, zero_add] at h

theorem Copula.mono_y (C : Copula F) (hx : UnitPt x) (s0 : 0 ≤ s)
    (st : s ≤ t) (t1 : t ≤ 1) : F x s ≤ F x t :=
  C.flip.mono_x s0 st t1 hx

theorem Copula.lip_x (C : Copula F) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1)
    (hs : UnitPt s) : F y s - F x s ≤ y - x := by
  have h := C.rect x0 xy y1 hs.1 hs.2 le_rfl
  unfold Mass at h
  rw [C.oneRight ⟨x0,xy.trans y1⟩, C.oneRight ⟨x0.trans xy,y1⟩] at h
  linarith

theorem Copula.lip_y (C : Copula F) (hx : UnitPt x) (s0 : 0 ≤ s)
    (st : s ≤ t) (t1 : t ≤ 1) : F x t - F x s ≤ t - s :=
  C.flip.lip_x s0 st t1 hx

theorem Copula.nonneg (C : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    0 ≤ F x y := by
  simpa only [C.zeroLeft hy] using C.mono_x le_rfl hx.1 hx.2 hy

theorem Copula.le_x (C : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    F x y ≤ x := by
  simpa only [C.oneRight hx] using C.mono_y hx hy.1 hy.2 le_rfl

theorem Copula.le_y (C : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    F x y ≤ y := C.flip.le_x hy hx

theorem Copula.lower (C : Copula F) (hx : UnitPt x) (hy : UnitPt y) :
    x + y - 1 ≤ F x y := by
  have h := C.lip_y hx hy.1 hy.2 le_rfl
  rw [C.oneRight hx] at h
  linarith

theorem Mass.refl (h : Mass F (1-y) (1-x) (1-t) (1-s)) :
    Mass (survivalTransform F) x y s t := by
  unfold Mass survivalTransform at *
  linarith

theorem Chord.reflect {f : ℝ → ℝ} {u : ℝ} (h : Chord f (1-t) (1-y) (1-x)) :
    Chord (fun z => z + u - 1 + f (1-z)) x y t := by
  unfold Chord at *
  linarith

theorem Copula.survival (C : Copula F) : Copula (survivalTransform F) where
  zeroLeft := by
    intro u hu
    unfold survivalTransform
    rw [sub_zero, C.oneLeft hu.reflect]
    ring
  zeroRight := by
    intro u hu
    unfold survivalTransform
    rw [sub_zero, C.oneRight hu.reflect]
    ring
  oneLeft := by
    intro u hu
    unfold survivalTransform
    rw [sub_self, C.zeroLeft hu.reflect]
    ring
  oneRight := by
    intro u hu
    unfold survivalTransform
    rw [sub_self, C.zeroRight hu.reflect]
    ring
  rect := by
    intro a b c d a0 ab b1 c0 cd d1
    exact (C.rect (sub_nonneg.mpr b1) (sub_le_sub_left ab _) (sub_le_self _ a0)
      (sub_nonneg.mpr d1) (sub_le_sub_left cd _) (sub_le_self _ c0)).refl

theorem Shaped.survival (C : Shaped F) : Shaped (survivalTransform F) where
  toCopula := C.toCopula.survival
  bend := by
    constructor
    · intro u u0 u1 x y z x0 xy yz z1
      exact (C.bend.1 (sub_nonneg.mpr u1) (sub_le_self _ u0) (sub_nonneg.mpr z1)
        (sub_le_sub_left yz 1) (sub_le_sub_left xy 1) (sub_le_self _ x0)).reflect
    · intro u u0 u1 x y z x0 xy yz z1
      have h := C.bend.2 (sub_nonneg.mpr u1) (sub_le_self _ u0) (sub_nonneg.mpr z1)
        (sub_le_sub_left yz 1) (sub_le_sub_left xy 1) (sub_le_self _ x0)
      unfold Chord survivalTransform at *
      linarith

end CommonBounds
