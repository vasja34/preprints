import SymplecticTomography.Walks

/-! The six observations on the worksheet, with arbitrary unknown Gram matrix. -/
noncomputable section
open Matrix Real Set

namespace SymplecticTomography.Four

/-- Two calibrated cuts, one joint probability and three converted joint probabilities. -/
def message (a b c : ℝ) (G : Form I) : Prop :=
  decodeTail (readRank (.cut (axis (x 0))) G) = 1 ∧
  decodeTail (readRank (.cut (axis (x 1))) G) = 1 ∧
  axisMeet (x 0) (x 1) G = 1/4 ∧
  unsector (axisMeet (x 0) (y 0) G) = a ∧
  unsector (axisMeet (x 0) (y 1) G) = b ∧
  unsector (axisMeet (x 1) (y 1) G) = c

theorem message_unique {a b c : ℝ} {G H : Form I}
    (hg : G ∈ model I) (hh : H ∈ model I)
    (mg : message a b c G) (mh : message a b c H) : G = H := by
  have cut (K : Form I) (hk : K ∈ model I) (i : I) :
      decodeTail (readRank (.cut (axis (x i))) K) = K (x i) (x i) := by
    simp only [readRank,energy_axis]
    exact tail_left hk.1.diag_pos.le
  have score (K : Form I) (hk : K ∈ model I) (i j : I) :
      sector (unsector (axisMeet (x i) (y j) K)) = axisMeet (x i) (y j) K := by
    rw [Mixed.axis_sector, sector_left (corr_mem hk.1 (axis_ne _) (axis_ne _))]
  obtain ⟨g₀,g₁,g₂,g₃,g₄,g₅⟩ := mg
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := mh
  refine mixed_unique hg hh (fun i => ?_) ⟨fun i j hij => ?_,fun i j hij => ?_⟩
  · rw [← cut _ hg i,← cut _ hh i]
    fin_cases i
    · exact g₀.trans h₀.symm
    · exact g₁.trans h₁.symm
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact g₂.trans h₂.symm
  · rw [← score _ hg i j,← score _ hh i j]
    apply congrArg sector
    fin_cases i <;> fin_cases j
    · exact g₃.trans h₃.symm
    · exact g₄.trans h₄.symm
    · exact absurd hij (by decide)
    · exact g₅.trans h₅.symm

/-- The right-hand side is the conclusion of reconstruction, not a restriction on the input. -/
theorem message_iff (G : Form I) (s u : ℝ) :
    G ∈ model I ∧ message (s/√(2+s^2)) (1/√(2+u^2)) (u/√(2+u^2)) G ↔ G = matrix s u := by
  have hw : message (s/√(2+s^2)) (1/√(2+u^2)) (u/√(2+u^2)) (matrix s u) := by
    have ht : decodeTail (tailRank 1) = 1 := tail_left (by norm_num)
    have hz : sector 0 = 1/4 := by
      rw [sector,arccos_zero]
      have := pi_pos
      field_simp
      ring
    simp only [message,readRank,energy_axis,Mixed.axis_sector]
    have he (a b : Phase I) := sector_left (corr_mem (mem s u).1 (axis_ne a) (axis_ne b))
    simp only [he]
    simp only [axis_corr]
    norm_num [entries,S,x,y,ht,hz]
  constructor
  · rintro ⟨hg,m⟩
    exact message_unique hg (mem _ _) m hw
  · rintro rfl
    exact ⟨mem _ _,hw⟩

theorem envelope (G : Form I) :
    (G ∈ model I ∧ message (1/√3) (1/√3) (-1/√3) G →
      G = matrix 1 (-1) ∧ integerEnergy seventh G = 12 ∧ integerEnergy (walk 2) G = 21) ∧
    (G ∈ model I ∧ message (-1/√3) (1/√3) (1/√3) G →
      G = matrix (-1) 1 ∧ integerEnergy seventh G = 12 ∧ integerEnergy (walk 2) G = 25) := by
  obtain ⟨_,a,b,_,_,c,d,_⟩ := changed_values
  have hr := message_iff G 1 (-1)
  have hl := message_iff G (-1) 1
  norm_num at hr hl
  simp only [one_div]
  rw [hr,hl]
  exact ⟨fun h => ⟨h, h.symm ▸ a, h.symm ▸ c⟩,fun h => ⟨h,h.symm ▸ b,h.symm ▸ d⟩⟩

/-- One drawing realizing the table. Endpoints depend on that choice, lengths do not. -/
theorem endpoint (s u : ℝ) (k : ℤ) :
    let T := fromBlocks 1 (S s u) 0 1
    let v := T *ᵥ realLabel (walk k)
    T ∈ symplecticGroup I ℝ ∧ Tᵀ*T = matrix s u ∧
    v (x 0) = 1+s+k ∧ v (x 1) = 2+k*u ∧ v (y 0) = 1 ∧ v (y 1) = k := by
  have hs : (S s u)ᵀ = S s u := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨shear_picture.1.mpr hs, shear_picture.2 hs, ?_⟩
  norm_num [I,S,x,y,realLabel,walk,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two]
  constructor <;> ring

end SymplecticTomography.Four
namespace SymplecticTomography.Plane

/-- Sector zero starts at the bottom of the dial. The horizontal arrow has offset
zero. The two other arrows have offsets one and three. -/
def slip (k : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun j => k ≤ j.val ∧ j.val < k + 4

/-- The entire interior of a sector gives the same sign. Boundary rays are excluded. -/
theorem dial_slot (i : Fin 8) {t : ℝ} (hl : i.val < t) (hr : t < (i.val : ℝ)+1)
    {k : ℕ} (hk : k ≤ 4) :
    let θ := t*π/4 - π/2
    let α := (k:ℝ)*π/4
    0 ≤ cos θ*cos α + sin θ*sin α ↔ i ∈ slip k := by
  dsimp only
  let z := (t-k)*π/4
  rw [← cos_sub, show t*π/4-π/2-k*π/4 = z-π/2 by unfold z; ring,cos_sub_pi_div_two]
  simp only [slip, Finset.mem_filter, Finset.mem_univ, true_and]
  have hv : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  have hm : (0:ℝ) ≤ i.val := by positivity
  have top : t < 8 := by
    have hi : i.val + 1 ≤ 8 := i.isLt
    exact lt_of_lt_of_le hr (by exact_mod_cast hi)
  have hn : (0:ℝ) ≤ k := by positivity
  have mul (a b : ℝ) (hab : a < b) := mul_lt_mul_of_pos_right hab pi_pos
  by_cases h : k ≤ i.val
  · have hp : 0 < z := div_pos (mul_pos (sub_pos.mpr
      (lt_of_le_of_lt (by exact_mod_cast h) hl)) pi_pos) (by norm_num)
    by_cases g : i.val < k + 4
    · have ht : t-k < 4 := by
        have hi : (i.val:ℝ)+1 ≤ k+4 := by exact_mod_cast (show i.val+1 ≤ k+4 from g)
        linarith
      exact iff_of_true (sin_pos_of_pos_of_lt_pi hp (by unfold z; linarith [mul _ _ ht])).le ⟨h,g⟩
    · have ht : 4 < t-k := by
        have hi : (k:ℝ)+4 ≤ i.val := by exact_mod_cast (not_lt.mp g)
        linarith
      have hs := sin_pos_of_pos_of_lt_pi
        (show 0 < z-π by unfold z; linarith [mul _ _ ht])
        (show z-π < π by unfold z; linarith [mul _ _ (show t-k < 8 by linarith)])
      rw [sin_sub_pi] at hs
      exact iff_of_false (by linarith) (fun w => g w.2)
  · have ht : t < k := by
      have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast (show i.val+1 ≤ k from not_le.mp h)
      exact hr.trans_le hi
    have hs := sin_pos_of_pos_of_lt_pi
      (show 0 < -z by unfold z; linarith [mul _ _ (show t-k < 0 by linarith)])
      (show -z < π by unfold z; linarith [mul _ _ (show -4 < t-k by linarith)])
    rw [sin_neg] at hs
    exact iff_of_false (by linarith) (fun w => h w.1)

theorem dial_arrows (θ : ℝ) :
    (0 ≤ cos θ*cos (π/4) + sin θ*sin (π/4) ↔ 0 ≤ cos θ + sin θ) ∧
    (0 ≤ cos θ*cos (3*π/4) + sin θ*sin (3*π/4) ↔ 0 ≤ -cos θ + sin θ) := by
  rw [show 3*π/4 = π-π/4 by ring,cos_pi_sub,sin_pi_sub,cos_pi_div_four,sin_pi_div_four,
    mul_neg,← neg_mul,← add_mul,← add_mul]
  have hp : 0 < √2/2 := by positivity
  exact ⟨⟨fun h => nonneg_of_mul_nonneg_left h hp, fun h => mul_nonneg h hp.le⟩,
    ⟨fun h => nonneg_of_mul_nonneg_left h hp, fun h => mul_nonneg h hp.le⟩⟩

theorem dial_count :
    (slip 0).card = 4 ∧ (slip 1).card = 4 ∧ (slip 3).card = 4 ∧
    slip 0 ∩ slip 1 = {1,2,3} ∧ slip 0 ∩ slip 3 = {3} ∧
    axisMeet x y (sample 1) = ((slip 0 ∩ slip 1).card : ℝ)/8 ∧
    axisMeet x y (sample (-1)) = ((slip 0 ∩ slip 3).card : ℝ)/8 := by
  have h := sign_example.2.2.2.2.2.2.2
  rw [show (slip 0 ∩ slip 1).card = 3 by decide, show (slip 0 ∩ slip 3).card = 1 by decide]
  norm_num [h.1,h.2]
  decide

end SymplecticTomography.Plane
namespace SymplecticTomography.Four

/-- A point of the open disk determines precisely one positive rise. -/
theorem hemisphere (p q : ℝ) :
    ((∃ z : ℝ, 0 < z ∧ p^2 + q^2 + z^2 = 1) ↔ p^2 + q^2 < 1) ∧
    (∀ z : ℝ, 0 < z → p^2 + q^2 + z^2 = 1 → z = √(1-(p^2+q^2)) ∧
      (1/z)^2 = 1/(1-(p^2+q^2))) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨z,hz,he⟩
    linarith [sq_pos_of_pos hz]
  · intro h
    have hp := sub_pos.mpr h
    exact ⟨_, sqrt_pos.mpr hp, by rw [sq_sqrt hp.le]; ring⟩
  · intro z hz he
    rw [show 1 - (p^2+q^2) = z^2 by linarith,sqrt_sq hz.le,div_pow,one_pow]
    simp

theorem slice :
    (∀ q z : ℝ, (3/5 : ℝ)^2 + q^2 + z^2 = 1 ↔ q^2 + z^2 = (4/5)^2) ∧
    (√(1-((3/5)^2+(3/5)^2)) = √7/5) ∧
    (∀ z : ℝ, (3/5 : ℝ)^2 + (4/5)^2 + z^2 = 1 → z = 0) := by
  refine ⟨fun q z => ⟨fun h => by linarith,fun h => by linarith⟩,?_,?_⟩
  · rw [show 1-((3/5 : ℝ)^2+(3/5)^2) = 7/5^2 by norm_num,
      sqrt_div (by norm_num),sqrt_sq (by norm_num)]
  · intro z h
    nlinarith

end SymplecticTomography.Four

namespace SymplecticTomography.Three

/-- Full horizontal steps with three first arrows perpendicular and of unit length. -/
def steps : Sq (Fin 3) := !![1,-1,2;-1,0,1;2,1,-2]

/-- Columns are indexed first. The lower triangle is ignored by represents. -/
def scores : Fin 3 → Vec (Fin 3) :=
  ![![1/√7,0,0],![-1/√3,0,0],![2/√10,1/√10,-2/√10]]

theorem reconstruction (G : Form (Fin 3)) :
    represents 1 scores G ↔ G = assemble 1 steps := by
  have hs : stepsᵀ = steps := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have he : represents 1 scores (assemble 1 steps) := by
    refine ⟨assemble_model PosDef.one hs,rfl,fun j i h => ?_⟩
    rw [assembled_code hs,one_mulVec]
    fin_cases j <;> fin_cases i <;> first | exact absurd h (by decide) |
      norm_num [scores,steps,scale,pair,Fin.sum_univ_succ,dotProduct]
  constructor
  · intro h
    exact code_unique h.1 he.1 (h.2.1.trans he.2.1.symm)
      fun j i hij => (h.2.2 j i hij).trans (he.2.2 j i hij).symm
  · rintro rfl
    exact he

theorem recover_order :
    budget (Fin 3) = 12 ∧ Fintype.card (Up (Fin 3)) = 6 ∧
    let t (i : Fin 3) := steps.col i
    let r (i : Fin 3) := radiusSq 1 (headSet i) (scores i)
    let a (i : Fin 3) := numerator 1 (headSet i) 1 (t i)
    let l (i : Fin 3) := recoveredScale 1 (headSet i) 1 (t i) (scores i)
    r 2 = 9/10 ∧ a 2 = 1 ∧ l 2 = √10 ∧
    r 1 = 1/3 ∧ a 1 = 2 ∧ l 1 = √3 ∧
    r 0 = 1/7 ∧ a 0 = 6 ∧ l 0 = √7 := by
  have he := up_card (ι := Fin 3)
  norm_num [budget] at he
  refine ⟨by norm_num [budget],by omega,?_⟩
  have hr (i : Fin 3) := (lift_energy (A := (1 : Sq (Fin 3))) PosDef.one (headSet i) (scores i)).symm
  dsimp only
  simp only [recoveredScale,hr]
  norm_num [numerator,residual,pair,dotProduct,Fin.sum_univ_succ,
    lift_one,steps,scores,div_pow,sq_sqrt,← sq, -Real.sqrt_div, -Real.sqrt_div']

end SymplecticTomography.Three
