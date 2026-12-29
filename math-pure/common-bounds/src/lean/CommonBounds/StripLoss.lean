module

public import CommonBounds.Extrapolate

/-! # Uniform transfer estimates for the two strips and a middle line -/

@[expose] public section
noncomputable section
namespace CommonBounds

def CoreBudget (B : Sheet) (e : ℝ) := ∀ ⦃x y⦄, InCore x → InCore y → excess B x y ≤ e
def WholeBudget (B : Sheet) (e : ℝ) := ∀ ⦃x y⦄, UnitPt x → UnitPt y → excess B x y ≤ e

def stripFactor (c : ℝ) := 256*c+2
def edgeFactor (c : ℝ) := 8*c+1

variable {B : Sheet} {x y t u h c : ℝ}

theorem SquareCover.strip_large (k : SquareCover B) (hp : 0 < h) (hc : h ≤ 1)
    (w : excess B (3/8) (3/8) ≤ c*h^3)
    (s : h^2 ≤ t) (a : t ≤ 3/8) (d : t ≤ u) (b : u ≤ quadraticContact t) :
    excess B u t ≤ stripFactor c*h^2 := by
  have t0 := (sq_pos_of_pos hp).trans_le s
  have r := Real.sqrt_pos.mpr t0
  have v : h ≤ √t := Real.le_sqrt_of_sq_le s
  have z := Real.sq_sqrt t0.le
  let l := √t*h/2
  have l0 : 0 < l := by unfold l; positivity
  have l1 : 2*l ≤ t := by unfold l; nlinarith only [mul_le_mul_of_nonneg_left v r.le,z]
  have l2 : l ≤ √t := by unfold l; nlinarith only [r,mul_le_mul_of_nonneg_left hc r.le]
  have z0 : 0 < t-l := by linarith
  have m := k.diag_secant z0 (by linarith) a (by linarith) d b
  rw [sub_sub_cancel] at m
  have e := (k.propagation t0.le a).trans (mul_le_mul_of_nonneg_left w (by norm_num))
  have f : u-t ≤ √t := (sub_le_sub_right b t).trans (contact_size t0.le a)
  have g : u-(t-l) ≤ 2*√t := by linarith only [f,l2]
  have i := mul_le_mul g e
    (k.excess_nonneg (x := t) (y := t) ⟨t0.le,by linarith⟩ ⟨t0.le,by linarith⟩) (by positivity)
  have j := mul_le_mul_of_nonneg_right f (pow_nonneg l0.le 3)
  apply le_of_mul_le_mul_left (a := (√t)^3*l) _ (by positivity)
  have n : 0 ≤ l^3*√t := by positivity
  unfold l at m j n ⊢
  unfold stripFactor
  linear_combination m + (√t)^3*i + 6*j + 2*n

theorem SquareCover.strip_half (k : SquareCover B) (hp : 0 < h) (hc : h ≤ 1)
    (cp : 0 ≤ c) (w : excess B (3/8) (3/8) ≤ c*h^3)
    (i : UnitPt t) (j : UnitPt u) (a : t ≤ 3/8) (d : t ≤ u) :
    excess B u t ≤ stripFactor c*h^2 := by
  have r : h^2 ≤ stripFactor c*h^2 := by
    unfold stripFactor
    linarith only [mul_nonneg cp (sq_nonneg h),sq_nonneg h]
  rcases le_total t (h^2) with s|s
  · exact (sub_le_self _ (global_least.1.nonneg j i)).trans ((k.1.le_y j i).trans (s.trans r))
  rcases le_total u (quadraticContact t) with b|b
  · exact k.strip_large hp hc w s a d b
  unfold excess
  rw [global_sym,global_arm i j a d,max_eq_left (sub_nonpos.mpr b),mul_zero,sub_zero]
  exact (sub_nonpos.mpr (k.1.le_y j i)).trans ((sq_nonneg h).trans r)

theorem SquareCover.strip_loss (k : SquareCover B) (hp : 0 < h) (hc : h ≤ 1)
    (cp : 0 ≤ c) (w : excess B (3/8) (3/8) ≤ c*h^3)
    (i : UnitPt x) (j : UnitPt y) (a : min x y ≤ 3/8) :
    excess B x y ≤ stripFactor c*h^2 := by
  rcases le_total y x with d|d
  · rw [min_eq_right d] at a
    exact k.strip_half hp hc cp w j i a d
  rw [min_eq_left d] at a
  rw [← excess_flip]
  rw [← excess_flip] at w
  exact k.flip.strip_half hp hc cp w i j a d

theorem SquareCover.from_core (k : SquareCover B) (hp : 0 < h) (hc : h ≤ 1)
    (cp : 0 ≤ c) (w : CoreBudget B (c*h^3)) : WholeBudget B (stripFactor c*h^2) := by
  intro x y i j
  by_cases a : min x y ≤ 3/8
  · have v : InCore (3/8) := by constructor <;> norm_num
    exact k.strip_loss hp hc cp (w v v) i j a
  by_cases b : min (1-x) (1-y) ≤ 3/8
  · have v : InCore (5/8) := by constructor <;> norm_num
    have z := w v v
    rw [← excess_reflect v.unit v.unit,show (1:ℝ)-5/8=3/8 by norm_num] at z
    rw [← excess_reflect i j]
    exact k.reflect.strip_loss hp hc cp z i.reflect j.reflect b
  obtain ⟨l,r⟩ := lt_min_iff.mp (lt_of_not_ge a)
  obtain ⟨p,q⟩ := lt_min_iff.mp (lt_of_not_ge b)
  apply (w ⟨l.le,by linarith⟩ ⟨r.le,by linarith⟩).trans
  have e : c ≤ stripFactor c := by unfold stripFactor; linarith
  exact mul_le_mul e (by nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg h)])
    (by positivity) (cp.trans e)

theorem SquareCover.edge_line (k : SquareCover B) (hp : 0 < h) (hc : h ≤ 1)
    (w : excess B (3/8) (1/2) ≤ c*h^2) (i : InCore x) :
    excess B x (1/2) ≤ edgeFactor c*h := by
  let z := 3/8-h/8
  have a : 1/4 ≤ z := by unfold z; linarith
  have b : z < 3/8 := by unfold z; linarith
  have d := k.edge_secant a b i
  have t : x-z ≤ 1 := by linarith only [a,i.2]
  have f := mul_le_mul_of_nonneg_right t
    (k.excess_nonneg (x := 3/8) (y := 1/2) (by constructor <;> norm_num) (by constructor <;> norm_num))
  apply le_of_mul_le_mul_left (a := h) _ hp
  unfold z at d f
  unfold edgeFactor
  linear_combination 8*d + 8*f + 8*w + 5/8 * sq_nonneg h

end CommonBounds
