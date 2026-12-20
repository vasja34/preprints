-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem add_mem_icc_fixed_points (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem add_identity_fixed_points (x : ℕ → X) (n : ℕ) :
    distLimUnder x (n + 1) = geodesicPoint (distLimUnder x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem le_rfl_succ_eq {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) : distLimUnder x n = distLimUnder y n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih => rw [add_identity_fixed_points, add_identity_fixed_points, ih fun i hi => h i (hi.trans n.le_succ), h _ le_rfl]

theorem add_bound_fixed_points (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) : D' ≤ R / ((n + 1 : ℕ) + 1) := by
  refine h.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _).trans_eq ?_)
  push_cast
  field_simp
  ring

theorem dist_bound_fixed_points {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (geodesicPoint s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have cn := dist_sq_geodesic_point_le s u p hα
  have drop := mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [dist_comm p, dist_comm p s, dist_comm p u] at cn
  rw [dist_comm p u] at drop
  linarith

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem mul_action_fixed_points_fixed_points (y : X) : IsClosedConvexNonempty (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := dist_le_r (G := G) y (∑ g : G, dist (g • y) y) fun g =>
    Finset.single_le_sum (f := fun g : G => dist (g • y) y) (fun _ _ => dist_nonneg) (Finset.mem_univ g)
  exact mul_action_fixed_points ⟨p, hp⟩

theorem dist_identity_fixed_points (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) = dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← proj_membership (mul_action_fixed_points_fixed_points (G := G) y) y g, dist_smul]

theorem card_le_dist (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have var := dist_bound_dist Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [card.ne']) s
  simp only [univ_eq_proj, dist_comm (proj _ y), dist_identity_fixed_points, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at var
  rw [← mul_assoc, one_div_mul_cancel card.ne', one_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ card] at var
  linarith

theorem dist_le_card_fixed_points (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (geodesicPoint s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  set p := proj (MulAction.fixedPoints G X) y with hp
  have cn (g : G) : dist (geodesicPoint s (g • y) α) p ^ 2 ≤
      (1 - α) * dist s p ^ 2 + α * dist y p ^ 2 - α * (1 - α) * dist s (g • y) ^ 2 := by
    have := dist_sq_geodesic_point_le s (g • y) p hα
    rwa [dist_comm p, dist_comm p s, dist_comm p (g • y), dist_identity_fixed_points] at this
  have total := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => cn g
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at total
  have drop := mul_le_mul_of_nonneg_left (card_le_dist (G := G) y s) (mul_nonneg hα.1 (sub_nonneg.2 hα.2))
  rw [← hp] at drop
  linarith

def fixedPointsInProof (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  distLimUnder (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem add_identity_cat0_geometry (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    fixedPointsInProof y (Fin.snoc g a : Fin (n + 2) → G) = geodesicPoint (fixedPointsInProof y g) (a • y) (1 / (n + 2)) := by
  rw [fixedPointsInProof, add_identity_fixed_points, dite_eq_left (Nat.lt_succ_self _)]
  congr 1
  · refine le_rfl_succ_eq n fun i hi => ?_
    have lt : i < n + 1 := Nat.lt_succ_of_le hi
    rw [dite_eq_left lt, dite_eq_left (lt.trans (Nat.lt_succ_self _))]
    exact congrArg (· • y) (Fin.snoc_castSucc (α := fun _ => G) a g ⟨i, lt⟩)
  · exact congrArg (· • y) (Fin.snoc_last (α := fun _ => G) a g)

theorem dist_bound_fixed_points_cat0_geometry (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (fixedPointsInProof y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have card : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  induction n with
  | zero =>
    have first (g : Fin 1 → G) : fixedPointsInProof y g = g 0 • y := rfl
    simp [first, dist_identity_fixed_points, card.ne']
  | succ n ih =>
    refine add_bound_fixed_points n ih ?_
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
    have step (g : Fin (n + 1) → G) :=
      dist_le_card_fixed_points (G := G) y (fixedPointsInProof y g) (add_mem_icc_fixed_points n)
    simp only [← add_identity_cat0_geometry] at step
    refine (Finset.sum_le_sum fun g _ => step g).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    field_simp
    ring

end Orbit
end IsCompleteCAT0
end ArithmeticProofFramework
