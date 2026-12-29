module

public import FlagResolution.Repeated

/-! # Choosing two equal thresholds and one in a separate cell -/

@[expose] public section
noncomputable section
namespace FlagResolution.Phase
open Scores

variable {m j : ℕ} {r a b y p : ℝ}

theorem two_equal (hr : 0 < r) (hm : 0 < m)
    (l : |a| < r) (u : |b| < r) (b0 : b ≤ 0)
    (x : (j:ℝ)+1 ≤ distance m r a) (v : distance m r b = j+p)
    (pl : 0 ≤ p) (pu : p < 1) (e : shift m (-(a+b+b)) r = y) (s : |y| ≤ 2) :
    tent y - 2*(p-(2+y)/4)^2 ≤ 2*(m:ℝ)*error m r a b b := by
  have bb : cell m r b = j := by unfold cell; exact (Nat.floor_eq_iff (distance_bounds hr hm u).1).mpr ⟨by linarith,by linarith⟩
  have aa : j+1 ≤ cell m r a := Nat.le_floor (by push_cast; exact x)
  have k : (bit hr hm l).j ≠ (bit hr hm u).j := by
    intro f
    have h : cell m r a = cell m r b := congrArg Fin.val f
    omega
  have h : Bit.average (Bit.offset (bit hr hm l) (bit hr hm u) (bit hr hm u))
      (bit hr hm l) (bit hr hm u) (bit hr hm u) = y := (average_eq hr hm l u u).trans e
  have z := Bit.lower_square k (Bit.offset (bit hr hm l) (bit hr hm u) (bit hr hm u))
    (by rw [h]; exact s)
  have w : chance (bit hr hm u).a (bit hr hm u).x = p := by
    simp [bit,chance,b0,part,v,bb]
  dsimp only at z
  rw [inner hr hm l u u]
  rw [h,w] at z
  rw [h]
  exact z

end FlagResolution.Phase
