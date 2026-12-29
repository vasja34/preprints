module

public import CommonBounds.Response

/-! # The endpoint of zero initial slope -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Set Filter Topology

variable {q f : ℝ → ℝ} {h x y L : ℝ}

theorem zero_normal (q : ℝ → ℝ) (x : ℝ) : normalRatio q 0 x = commonBound q x x/x^2 := by
  norm_num [normalRatio,diagonalExcess,gammaSlope,criticalExponent]

theorem Slope.zero_floor (v : Slope q 0) (e : CoefficientCurve q 0 f)
    (i : h ∈ Ioc (0:ℝ) 1) : 1 ≤ h*f h := by
  rcases i.2.eq_or_lt with a|a
  · have j := v.trim i.1
    have d := (j.scaled zero_lt_one le_rfl).trans (j.normal_bound (e i) zero_lt_one le_rfl)
    norm_num [gammaSlope] at d
    rw [a,one_mul]
    exact a ▸ d
  have k := (tendsto_nhdsWithin_of_tendsto_nhds (a:=(0:ℝ)) (s:=Ioi (0:ℝ)) tendsto_id).add_const h
  rw [zero_add] at k
  apply ge_of_tendsto (k.mul (e i))
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr a)] with t j
  have b := v.paired i.1 j.1.le (by linarith [j.2])
  simp only [id_eq,zero_normal]
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos j.1)]
  linarith only [b]

theorem Shaped.above_product {F : Sheet} (g : Shaped F) (i : UnitPt x) (j : UnitPt y) :
    x*y ≤ F x y := by
  have d := g.bend.1 j.1 j.2 le_rfl i.1 i.2 le_rfl
  simp only [Chord,g.zeroLeft j,g.oneLeft j] at d
  linarith only [d]

theorem Slope.zero_shift (v : Slope q 0) (p : 0 < h) (u : h ≤ 1) :
    Under (commonBound (trimGap q h)) (fun x y => commonBound q x y+(1/h-1)*x*y) := by
  have d := (convex_ceiling v.tent).1
  apply (v.trim p).tent.under_symmetric
  · constructor
    · intro t t0 t1 a b c i l m j
      have w := d.bend.1 t0 t1 i l m j
      simp only [Chord] at w ⊢
      linarith only [w]
    intro t t0 t1 a b c i l m j
    have w := d.bend.2 t0 t1 i l m j
    simp only [Chord] at w ⊢
    linarith only [w]
  · intro x y i j
    rw [v.tent.symmetry i j]
    ring
  intro x y i j l
  rw [v.trimmed_top p i j l]
  apply max_le
  · obtain ⟨C,c,b⟩ := v.tent.exact_top i j l
    rw [← b]
    have r := sub_nonneg.mpr ((one_le_div p).mpr u)
    exact le_add_of_le_of_nonneg ((convex_ceiling v.tent).2.1 c i j)
      (mul_nonneg (mul_nonneg r i.1) j.1)
  have z : min x (y-h) ≤ x*y/h := by
    rcases le_total y h with a|a
    · exact (min_le_right _ _).trans ((sub_nonpos.mpr a).trans (div_nonneg
        (mul_nonneg i.1 j.1) p.le))
    exact (min_le_left _ _).trans ((le_div_iff₀ p).mpr (mul_le_mul_of_nonneg_left a i.1))
  refine z.trans ?_
  have k : x*y/h = x*y+(1/h-1)*x*y := by ring
  rw [k]
  exact add_le_add (d.above_product i j) le_rfl

theorem Slope.zero_bounds (v : Slope q 0) (e : CoefficientCurve q 0 f)
    (i : h ∈ Ioc (0:ℝ) 1) (l : Tendsto (normalRatio q 0) (𝓝[>] 0) (𝓝 L)) :
    1 ≤ h*f h ∧ h*f h ≤ h*L+(1-h) := by
  refine ⟨v.zero_floor e i,?_⟩
  have c : f h ≤ L+(1/h-1) := by
    apply le_of_tendsto_of_tendsto (e i) (l.add_const _)
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t j
    have b : UnitPt t := ⟨j.1.le,j.2⟩
    have z := v.zero_shift i.1 i.2 b b
    simp only [zero_normal]
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (sq_pos_of_pos j.1)]
    linarith only [z]
  have u := mul_le_mul_of_nonneg_left c i.1.le
  rwa [mul_add,mul_sub,mul_div_cancel₀ _ i.1.ne',mul_one] at u

theorem Slope.zero_response (v : Slope q 0) (e : CoefficientCurve q 0 f)
    (l : Tendsto (normalRatio q 0) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun h : ℝ => h*f h) (𝓝[>] 0) (𝓝 1) := by
  have a := ((tendsto_nhdsWithin_of_tendsto_nhds (a:=(0:ℝ)) (s:=Ioi (0:ℝ))
    tendsto_id).mul_const L).add_const 1
  rw [zero_mul,zero_add] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h i
    exact v.zero_floor e i
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h i
  exact (v.zero_bounds e i l).2.trans (add_le_add le_rfl (sub_le_self _ i.1.le))

theorem Slope.zero_exact (v : Slope q 0) (e : CoefficientCurve q 0 f)
    (i : h ∈ Ioc (0:ℝ) 1) (d : ∀ ⦃t⦄, 0 ≤ t → t ≤ h → inputDiagonal q t = 0) :
    h*f h = 1 := by
  have u : Under (commonBound (trimGap q h)) (fun x y => x*y/h) := by
    apply (v.trim i.1).tent.under_symmetric
    · constructor <;> intros t _ _ x y z _ _ _ _ <;> unfold Chord <;> dsimp only <;> apply le_of_eq <;> ring
    · intro x y _ _
      rw [mul_comm]
    intro x y a b l
    have z := ((v.trim i.1).tent.interval_top a b l).mp (le_refl _)
    rcases le_total y h with c|c
    · have k : inputTop (trimGap q h) x y ≤ inputDiagonal (trimGap q h) y := z.2 l le_rfl
      rw [v.tent.trim_same b c,d b.1 c] at k
      exact k.trans (div_nonneg (mul_nonneg a.1 b.1) i.1.le)
    exact z.1.trans ((le_div_iff₀ i.1).mpr (mul_le_mul_of_nonneg_left c a.1))
  refine le_antisymm ?_ (v.zero_floor e i)
  apply (le_div_iff₀' i.1).mp
  apply le_of_tendsto (e i)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t j
  have b : UnitPt t := ⟨j.1.le,j.2⟩
  rw [zero_normal,div_le_iff₀ (sq_pos_of_pos j.1)]
  exact (u b b).trans_eq (by ring)

end CommonBounds
