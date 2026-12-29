module

public import CommonBounds.Average

/-! # An explicit rate for alternating directional majorants -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Real

variable {F : Sheet} {m n k : ℕ} {e v : ℝ}

theorem StageError.weaken (q : StageError F n e) (a : e ≤ v) : StageError F n v :=
  fun _ _ i j => (q i j).trans (add_le_add_right a _)

theorem Copula.first_rate (c : Copula F) (q : 0 < n) : StageError F n (1/4) := by
  intro x y i j
  have t := c.vertical q i le_rfl j.1 j.2 le_rfl
  unfold Chord at t
  rw [(c.stages n).zeroRight i,(c.stages n).oneRight i] at t
  have w := c.hull_copula
  unfold addOffset
  rcases le_total x y with a|a
  · nlinarith only [t,w.le_x i j,sq_nonneg (x-1/2), mul_le_mul_of_nonneg_left a i.1]
  nlinarith only [t,w.le_y i j,sq_nonneg (y-1/2), mul_le_mul_of_nonneg_left a j.1]

theorem short_rate (c : Copula F) (q : 0 < n) (s : n ≤ 20) :
    StageError F n (3/(4*√n)) := by
  have z : (0:ℝ) < n := by exact_mod_cast q
  have a := sqrt_pos_of_pos z
  by_cases b : n ≤ 9
  · have u : (n:ℝ) ≤ 9 := by exact_mod_cast b
    have w : √n ≤ 3 := by nlinarith only [sq_sqrt z.le,u,a]
    exact (c.first_rate q).weaken ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have w := c.block_rate (c.first_rate (show 0 < 1 by decide)) (by norm_num)
    (show 0 < 2 by decide) (by decide) (show 0 < n-1 by omega)
  rw [Nat.add_sub_of_le q] at w
  have u : (n:ℝ) ≤ 20 := by exact_mod_cast s
  have r : √n ≤ 9/2 := by nlinarith only [sq_sqrt z.le,u,a]
  have v : (9:ℝ) ≤ ↑(n-1) := by exact_mod_cast (show 9 ≤ n-1 by omega)
  apply w.weaken
  apply le_trans (b:=1/6)
  · norm_num
    field_simp
    linarith
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem scale_rate (c : Copula F) (n : ℕ) (q : 0 < n) : StageError F n (3/(4*√n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases s : n ≤ 20
    · exact short_rate c q s
    let m := n/3
    let k := ⌊2*√n/3⌋₊
    have m0 : 0 < m := by unfold m; omega
    have mn : m < n := by unfold m; omega
    have g : (21:ℝ) ≤ n := by exact_mod_cast (show 21 ≤ n by omega)
    have t : 0 < √n := by positivity
    have d : (9:ℝ)/2 ≤ √n := by nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    have km : 3 ≤ k := Nat.le_floor (by norm_num;linarith)
    have k0 : 0 < k := by omega
    have km' : (3:ℝ) ≤ k := by exact_mod_cast km
    have kp : (k:ℝ) ≤ 2*√n/3 := Nat.floor_le (by positivity)
    have kq : 2*√n/3 < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have s1 : √n ≤ 2*k := by linarith
    have s2 : (k:ℝ)^2 ≤ 4*n/9 := by
      nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
        pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) kp 2]
    have m1 : (n:ℝ) ≤ 4*m := by exact_mod_cast (show n ≤ 4*m by unfold m; omega)
    have m2 : 2*(n:ℝ) ≤ 3*↑(n-m) := by
      exact_mod_cast (show 2*n ≤ 3*(n-m) by unfold m; omega)
    have j : √n ≤ 2*√m := by
      nlinarith only [m1,t,sqrt_nonneg (m:ℝ),sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
        sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)]
    have np := Nat.sub_pos_of_lt mn
    have w := c.block_rate (ih m mn m0) (by positivity) k0 m0 np
    rw [Nat.add_sub_of_le mn.le] at w
    apply w.weaken
    rw [show 3/(4*√n) = 1/(2*√n)+1/(4*√n) by field_simp;ring]
    apply add_le_add
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    have u : (k:ℝ)^2/(4*↑(n-m)) ≤ 1/6 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have v : 3/(4*√m) ≤ 3/(2*√n) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    have a := mul_le_mul u v (by positivity) (by norm_num)
    convert a using 1 <;> ring

end CommonBounds
