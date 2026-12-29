module

public import CommonBounds.Zigzag
public import CommonBounds.Certificate

/-! # The benchmark, the ratio and the failed pointwise maximum -/

@[expose] public section
noncomputable section
namespace CommonBounds
open Real Filter Topology

def independence : Sheet := fun x y => x*y
def quadraticGap (x : ℝ) := x-x^2

theorem independent_input : BelowDiag squareCeiling independence := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro u _; exact zero_mul u
  · intro u _; exact mul_zero u
  · intro u _; exact one_mul u
  · intro u _; exact mul_one u
  · intro x y s t _ a _ _ b _
    unfold Mass independence
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  intro t _
  exact (sq t).symm.le

theorem independent_shaped : Shaped independence := by
  refine ⟨independent_input.1,?_,?_⟩ <;>
    intro u _ _ x y z _ _ _ _ <;> unfold Chord independence <;> exact le_of_eq (by ring)

theorem quadratic_tent : Tent quadraticGap where
  bend := by
    intro x y z _ i j _
    unfold Chord quadraticGap
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j))
      (sub_nonneg.mpr (i.trans j))]
  pos := by intro t i; unfold quadraticGap; nlinarith [i.1,i.2]
  cap := by intro t _; exact sub_le_self _ (sq_nonneg t)
  edge := by intro t _; unfold quadraticGap; nlinarith [sq_nonneg (1-t)]

theorem parabolic_quad : inputDiagonal quadraticGap = squareCeiling := by
  funext t
  unfold inputDiagonal quadraticGap squareCeiling
  ring

variable {x y t : ℝ}

theorem common_global (i : UnitPt x) (j : UnitPt y) : commonBound quadraticGap x y = quadraticBound x y := by
  have h := convex_ceiling quadratic_tent
  rw [parabolic_quad] at h
  exact le_antisymm (h.2.2 global_least.1 global_least.2.1 i j)
    (global_least.2.2 h.1 h.2.1 i j)

theorem sharp_input (i : UnitPt t) : independence t t = t^2 ∧
    ∀ ⦃F⦄, BelowDiag squareCeiling F → F t t ≤ t^2 :=
  ⟨(sq t).symm,fun _ f => f.2 i⟩

theorem relative_price (i : 0 < t) (j : t ≤ 1/4) :
    quadraticBound t t/independence t t = (4/√t-1)/3 := by
  rw [global_square i.le j,rootLevel,independence]
  have g := sqrt_pos_of_pos i
  field_simp
  linarith only [sq_sqrt i.le]

theorem relative_diverges :
    Tendsto (fun t => quadraticBound t t/independence t t) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  have l : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sqrt_zero] using
      (show ContinuousWithinAt (fun t : ℝ => √t) (Set.Ioi 0) 0 from
        continuous_sqrt.continuousAt.continuousWithinAt).tendsto
  have w := l.const_mul (3*M+1)
  rw [mul_zero] at w
  filter_upwards [w.eventually_le_const (show (0:ℝ)<4 by norm_num),
    Ioc_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num)] with t v j
  rw [relative_price j.1 j.2]
  linarith only [(le_div_iff₀ (sqrt_pos_of_pos j.1)).mpr v]

def quadraticTop : Sheet := fun x y => inputTop quadraticGap (min x y) (max x y)

theorem quad_supremum (i : UnitPt x) (j : UnitPt y) :
    (∃ C, BelowDiag squareCeiling C ∧ C x y = quadraticTop x y) ∧
    ∀ ⦃F⦄, BelowDiag squareCeiling F → F x y ≤ quadraticTop x y := by
  rw [← parabolic_quad]
  unfold quadraticTop
  rcases le_total x y with e|e
  · rw [min_eq_left e,max_eq_right e]
    exact ⟨quadratic_tent.exact_top i j e,fun _ f => quadratic_tent.obstacle f i j e⟩
  rw [min_eq_right e,max_eq_left e]
  obtain ⟨F,f,u⟩ := quadratic_tent.exact_top j i e
  exact ⟨⟨_,f.flip,u⟩,fun _ v => quadratic_tent.obstacle v.flip j i e⟩

theorem bad_diag (i : UnitPt x) : quadraticTop x x = x^2 := by
  obtain ⟨⟨F,f,u⟩,v⟩ := quad_supremum i i
  exact le_antisymm (u.ge.trans (f.2 i)) ((sq x).le.trans (v independent_input))

theorem bad_square :
    quadraticTop (1/4) (1/2) = 1/4 ∧ quadraticTop (1/2) (1/4) = 1/4 ∧
    quadraticTop (1/4) (1/4) + quadraticTop (1/2) (1/2) - quadraticTop (1/4) (1/2) - quadraticTop (1/2) (1/4) =
    -3/16 := by
  have i : UnitPt (1/4) := by constructor <;> norm_num
  have j : UnitPt (1/2) := by constructor <;> norm_num
  obtain ⟨⟨F,f,e⟩,d⟩ := quad_supremum i j
  obtain ⟨H,v,a⟩ := quad_gate.hit i.1 (by norm_num)
  have r : quadraticContact (1/4) = 1/2 := by
    rw [quadraticContact,ite_eq_left le_rfl]
    exact (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [r] at a
  have b := le_antisymm (e.ge.trans (f.1.le_x i j)) (a.ge.trans (d v))
  have w : quadraticTop (1/2) (1/4) = 1/4 := by
    unfold quadraticTop
    rw [min_comm,max_comm]
    exact b
  refine ⟨b,w,?_⟩
  rw [bad_diag i,bad_diag j,b,w]
  norm_num

end CommonBounds
