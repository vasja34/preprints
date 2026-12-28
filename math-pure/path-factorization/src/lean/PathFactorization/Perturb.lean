module

public import PathFactorization.Erasure
import Mathlib.Tactic.FinCases

/-! The norm bound uses a single actual cone addition in each branch. -/
@[expose] public section
noncomputable section
namespace PathFactorization.Mask
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal Classical

variable {E : Type*} [MetricSpace E] [RadialMetricAction E] [IsCompleteCAT0 E]

structure Three (E : Type*) where
  p : E
  q : E
  d : E

def list (H : Three E) : Fin 3 → E := ![H.p,H.q,(√h).toNNReal⁻¹ • H.d]

def Demand (H : Three E) (z : E) : Prop :=
  1 ≤ conePairing H.p z ∧ 1 ≤ conePairing H.q z ∧ √h ≤ conePairing H.d z

variable {H : Three E} {k : ℝ}

theorem demand_iff (H : Three E) (z : E) : Demand H z ↔ clears (list H) z 1 := by
  have hp : 0 < √h := by linarith [root_bounds.1]
  have he : 1 ≤ conePairing z ((√h).toNNReal⁻¹ • H.d) ↔ √h ≤ conePairing H.d z := by
    rw [matrix_identity_cat0_geometry,NNReal.coe_inv,Real.coe_toNNReal _ hp.le,
      matrix_identity,le_inv_mul_iff₀ hp,mul_one]
  constructor
  · rintro ⟨ha,hb,hc⟩ i
    fin_cases i
    · exact (matrix_identity H.p z) ▸ ha
    · exact (matrix_identity H.q z) ▸ hb
    · exact he.mpr hc
  · exact fun h => ⟨(h 0).trans_eq (matrix_identity z H.p),
      (h 1).trans_eq (matrix_identity z H.q),he.mp (h 2)⟩

structure Plane (H : Three E) (k : ℝ) where
  z : ℝ → ℝ → E
  norm : ∀ a b : ℝ, 0 ≤ b → b ≤ a → radius (z a b)^2 = 2*a^2+b^2
  first : ∀ a b : ℝ, 0 ≤ b → b ≤ a → conePairing H.p (z a b) = a
  second : ∀ a b : ℝ, 0 ≤ b → b ≤ a → conePairing H.q (z a b) = a
  third : ∀ a b : ℝ, 0 ≤ b → b ≤ a → conePairing H.d (z a b) = k*a+(h-k)*b

structure Probe (P : Plane H k) (Y : E) (u v J : ℝ) : Prop where
  bound : radius Y ^ 2 ≤ 3
  left : u ≤ conePairing H.p Y
  right : u ≤ conePairing H.q Y
  last : v ≤ conePairing H.d Y
  cross : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a ≤ 1 → b ≤ point k → conePairing (P.z a b) Y ≤ J

theorem improves {u v s J : ℝ} {P : Plane H k} {Y : E}
    (hk : 0 ≤ k) (ht : k ≤ 1/2) (G : Gain k u v s J) (B : Probe P Y u v J) :
    ∃ z, Demand H z ∧ radius z ^ 2 < base k - saving := by
  let a := 1-step*u
  let b := point k - step*s
  have hp : 0 < step := by unfold step; norm_num
  have hb : 0 ≤ b := by
    unfold b step
    linarith [G.sTop,(point_bounds hk ht).1]
  have ha : b ≤ a := by
    unfold b a step
    linarith [G.sPos,G.uTop,(point_bounds hk ht).2]
  have h₁ : a ≤ 1 := sub_le_self _ (mul_nonneg hp.le G.uPos)
  have h₂ : b ≤ point k := sub_le_self _ (mul_nonneg hp.le G.sPos)
  let w := P.z a b
  let e := step.toNNReal • Y
  have aug (x : E) : conePairing x w + step*conePairing x Y ≤ conePairing x (w ⊞₂ e) := by
    have hx := matrix_bound x w e
    unfold e at hx
    rw [matrix_identity_cat0_geometry, Real.coe_toNNReal _ hp.le] at hx
    exact hx
  refine ⟨w ⊞₂ e,⟨?_,?_,?_⟩,?_⟩
  · apply le_trans _ (aug H.p)
    rw [show conePairing H.p w = a from P.first a b hb ha]
    unfold a
    linarith [mul_le_mul_of_nonneg_left B.left hp.le]
  · apply le_trans _ (aug H.q)
    rw [show conePairing H.q w = a from P.second a b hb ha]
    unfold a
    linarith [mul_le_mul_of_nonneg_left B.right hp.le]
  · apply le_trans _ (aug H.d)
    rw [show conePairing H.d w = _ from P.third a b hb ha]
    have he : k*a+(h-k)*b + step*v = √h := by
      unfold a b
      rw [← G.balance,← point_identity ht]
      ring
    linarith [mul_le_mul_of_nonneg_left B.last hp.le]
  · have hnorm : radius w ^ 2 = 2*a^2+b^2 := P.norm _ _ hb ha
    have hw : conePairing w Y ≤ J := B.cross a b hb ha h₁ h₂
    have he : radius (w ⊞₂ e) ^ 2 =
        base k - 2*step*(2*u + point k*s - conePairing w Y) +
          step^2*(2*u^2+s^2+radius Y^2) := by
      unfold e
      rw [pow_eq_matrix,hnorm,valuation_identity_distance_under_scaling,
        matrix_identity_cat0_geometry,Real.coe_toNNReal _ hp.le]
      unfold base a b
      ring
    have hc : 2*u^2+s^2+radius Y^2 ≤ 8 := by
      nlinarith [G.uPos,G.uTop,G.sPos,G.sTop,B.bound]
    rw [he]
    unfold step saving
    linarith [G.strict]

end PathFactorization.Mask
