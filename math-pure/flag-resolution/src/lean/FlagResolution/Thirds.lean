module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.WLOG
public import Mathlib.Tactic.Linarith

/-! # A single simultaneous approximation by integers within one third -/

@[expose] public section
noncomputable section
namespace FlagResolution.Cells
open Set Filter Topology

def box (u : ℝ) : Fin 3 :=
  ⟨⌊3*Int.fract u⌋₊,by
    rw [Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg _))]
    push_cast
    linarith [Int.fract_lt_one u]⟩

theorem proximity {u v : ℝ} (h : box u = box v) : |Int.fract u - Int.fract v| < 1/3 := by
  have t : ⌊3*Int.fract u⌋₊ = ⌊3*Int.fract v⌋₊ := congrArg Fin.val h
  have p (x : ℝ) := Nat.floor_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (Int.fract_nonneg x))
  have a := p u
  have b := Nat.lt_floor_add_one (3*Int.fract u)
  rw [t] at a b
  exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (3*Int.fract v)], by linarith [p v]⟩

variable {ι : Type} [Fintype ι]

theorem approximation (x : ι → ℝ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 3^Fintype.card ι ∧ ∃ z : ι → ℤ, ∀ i, |k*x i-z i| < 1/3 := by
  classical
  let b := 3^Fintype.card ι
  let code (j : Fin (b+1)) (i : ι) := box (j.val*x i)
  obtain ⟨u,v,d,h⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by simp [b])
  wlog l : v < u generalizing u v
  · exact this v u d.symm h.symm (lt_of_le_of_ne (le_of_not_gt l) d)
  refine ⟨u.val-v.val,by omega,by change u.val-v.val ≤ b; omega,
    fun i => ⌊u.val*x i⌋ - ⌊v.val*x i⌋,fun i => ?_⟩
  rw [Nat.cast_sub l.le,Int.cast_sub]
  have e : (u.val-(v.val:ℝ))*x i-((⌊u.val*x i⌋:ℝ)-⌊v.val*x i⌋) =
      Int.fract (u.val*x i) - Int.fract (v.val*x i) := by unfold Int.fract; ring
  rw [e]
  exact proximity (congrFun h i)

end FlagResolution.Cells
