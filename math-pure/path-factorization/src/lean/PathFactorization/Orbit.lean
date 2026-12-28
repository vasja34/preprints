module

public import PathFactorization.Witnesses

/-! A coordinatewise maximum of signed merger times is an invariant path.
Return to the original metric before normalizing it. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Mask
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open Finset
open scoped Classical NNReal

variable {I : Support}
abbrev Moves (I : Support) := Subgroup (Equiv.Perm (Word I))

def shuffled (c : Codes I) (p : Equiv.Perm (Word I)) : Codes I :=
  ⟨fun ij => c.val (p ij.1,p ij.2),
   fun i => c.property.1 (p i),fun i j => c.property.2.1 (p i) (p j),
   fun i j k hik => c.property.2.2 (p i) (p j) (p k) (p.injective.ne hik)⟩

def maximum (G : Moves I) (c : Codes I) (ij : Word I × Word I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun g : G => (shuffled c g.val).val ij)

theorem dominates (G : Moves I) (c : Codes I) (ij : Word I × Word I) (g : G) :
    (shuffled c g.val).val ij ≤ maximum G c ij :=
  Finset.le_sup' (fun g : G => (shuffled c g.val).val ij) (mem_univ g)

theorem max_valid (G : Moves I) (c : Codes I) : Valid (maximum G c) := by
  refine ⟨fun i => ?_,fun i j => ?_,fun i j k hik => ?_⟩
  · unfold maximum
    simp only [(shuffled c _).property.1,Finset.sup'_const]
  · apply le_antisymm
    · exact sup'_le _ _ fun g _ => ((shuffled c g.val).property.2.1 _ _).trans_le
        (dominates G c _ g)
    exact sup'_le _ _ fun g _ => ((shuffled c g.val).property.2.1 _ _).trans_le
      (dominates G c _ g)
  · exact sup'_le _ _ fun g _ => ((shuffled c g.val).property.2.2 i j k hik).trans
      (max_le_max (dominates G c _ g) (dominates G c _ g))

def envelope (G : Moves I) (c : Codes I) : Codes I :=
  ⟨maximum G c,max_valid G c⟩

def Fixed (G : Moves I) (c : Codes I) : Prop :=
  ∀ g : G, shuffled c g.val = c

theorem max_fixed (G : Moves I) (c : Codes I) : Fixed G (envelope G c) := by
  intro p
  apply Subtype.ext
  funext ij
  change maximum G c (p.val ij.1,p.val ij.2) = maximum G c ij
  apply le_antisymm
  · exact sup'_le _ _ fun g _ => dominates G c _ (g*p)
  refine sup'_le _ _ fun g _ => ?_
  have he := dominates G c (p.val ij.1,p.val ij.2) (g*p⁻¹)
  simpa [shuffled,Subgroup.coe_mul,Subgroup.coe_inv] using he

theorem envelope_dist (G : Moves I) (c : Codes I) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ g : G, dist (shuffled c g.val) c ≤ r) : dist (envelope G c) c ≤ r := by
  change dist (maximum G c) c.val ≤ r
  rw [dist_pi_le_iff hr]
  intro ij
  rw [Real.dist_eq,abs_le]
  have hi : c.val ij ≤ maximum G c ij := dominates G c ij 1
  refine ⟨by linarith,sub_le_iff_le_add.mpr ?_⟩
  refine sup'_le _ _ fun g _ => ?_
  have hc : dist (shuffled c g.val).val c.val ≤ r := h g
  have hj := (dist_pi_le_iff hr).mp hc ij
  rw [Real.dist_eq] at hj
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) hj)

theorem constants_eight :
    1+2*(upperConstant 8 : ℝ)*(inverseConstant 8 : ℝ) ≤ 64 ∧ lossFactor 8 ≤ 20 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : Real.log 8 = 3*Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have ha : penalty 8 ≤ 17/2 := by
    norm_num [penalty]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)]
  have hb := penalty_ge 8
  have hm : 0 < Information.minimum 8 := by
    unfold Information.minimum
    positivity
  have hr : √(Real.log 8) * (√(Information.minimum 8))⁻¹ = √12 := by
    rw [← div_eq_mul_inv,← Real.sqrt_div (by linarith : 0 ≤ Real.log 8)]
    congr 1
    rw [he,Information.minimum]
    norm_num
    field_simp
    ring
  have hu : √12 ≤ 7/2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  constructor
  · have hs : 0 ≤ penalty 8 := by linarith
    unfold upperConstant inverseConstant
    rw [Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity)]
    norm_num only [Nat.cast_ofNat]
    rw [mul_assoc,mul_assoc,hr]
    nlinarith [mul_le_mul ha hu (Real.sqrt_nonneg _) (by norm_num)]
  unfold lossFactor
  linarith

variable {B : GaussianGeometry ℚ} {ι : Type*} [Nonempty ι] {v : ι → B.M.F}

structure Symmetry (B : GaussianGeometry ℚ) (G : Moves I) (v : ι → B.M.F) where
  act : G → B.M.F → B.M.F
  isometry : ∀ g, Isometry (act g)
  zero : ∀ g, act g 0 = 0
  move : ∀ g c, act g (draw B I c) = draw B I (shuffled c g.val)
  permute : ∀ g i, ∃ j, act g (v j) = v i

variable {G : Moves I}

theorem fixed_optimizer (S : Symmetry B G v) (hd : 0 < depth v) (g : G) :
    S.act g (direction v) = direction v := by
  have hu : radius (S.act g (direction v)) = 1 := by
    rw [radius,← S.zero g,(S.isometry g).dist_eq]
    exact unit_direction v hd
  have hv : clears v (S.act g (direction v)) (depth v) := by
    intro i
    obtain ⟨j,hj⟩ := S.permute g i
    rw [← hj]
    have hh : radius (S.act g (v j)) = radius (v j) := by
      rw [radius,← S.zero g,(S.isometry g).dist_eq]
      rfl
    have hx := direction_clears v hd j
    rw [conePairing,hu,hh,(S.isometry g).dist_eq,← unit_direction v hd]
    exact hx
  have he := quadratic_bound v hd hu hv
  apply dist_eq_zero.mp
  by_contra hn
  have hn' := mul_pos hd (sq_pos_of_ne_zero hn)
  linarith

theorem near_symmetric (S : Symmetry B G v) (D : LocalTables B I) (n : letters I = 8)
    (hd : 0 < depth v) (c : Codes I) :
    dist (direction v) (draw B I (envelope G c)) ≤ 64 * dist (direction v) (draw B I c) := by
  let u := direction v
  let r := dist u (draw B I c)
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨hu,hl⟩ := bounds B I D
  have he : ∀ g : G, dist (shuffled c g.val) c ≤ (inverseConstant (letters I) : ℝ) * (2*r) := by
    intro g
    refine (hl.le_mul_dist _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← S.move, two_mul]
    refine (dist_triangle_right _ _ u).trans (add_le_add ?_ (dist_comm _ _).le)
    rw [show u = S.act g u from (fixed_optimizer S hd g).symm,(S.isometry g).dist_eq]
    exact (dist_comm _ _).le
  have hf := envelope_dist G c (by positivity) he
  have hm := (hu.dist_le_mul (envelope G c) c).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [n] at hm
  refine (dist_triangle_right u (draw B I (envelope G c)) (draw B I c)).trans ?_
  change r + _ ≤ 64*r
  linarith [mul_le_mul_of_nonneg_right constants_eight.1 hr]

end PathFactorization.Mask
