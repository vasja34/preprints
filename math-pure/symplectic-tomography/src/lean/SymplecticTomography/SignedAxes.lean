module
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import ArithmeticFoundation.PrimePowerFiltrations.GoodRuleTowers.AddEqMatrix
public import Mathlib

@[expose] public section

/-! Orthogonal signed axes in a filtration cone.
The only addition in the ambient space is twice the metric midpoint. -/
noncomputable section
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open scoped NNReal

namespace SymplecticTomography

structure SignedAxes (α X : Type) [DecidableEq α] [MetricSpace X] [RadialMetricAction X]
    [IsCompleteCAT0 X] where
  pos : α → X
  neg : α → X
  opposite : ∀ i, pos i ⊞₂ neg i = 0
  pp : ∀ i j, conePairing (pos i) (pos j) = if i = j then 1 else 0
  pn : ∀ i j, conePairing (pos i) (neg j) = if i = j then -1 else 0
  nn : ∀ i j, conePairing (neg i) (neg j) = if i = j then 1 else 0

namespace SignedAxes
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
variable {α : Type} [DecidableEq α] (F : SignedAxes α X)

/-- Use the other ray for a negative coefficient. -/
def part (i : α) (s : ℝ) : X :=
  if 0 ≤ s then s.toNNReal • F.pos i else (-s).toNNReal • F.neg i

theorem on_axis (i j : α) (s : ℝ) :
    conePairing (F.part j s) (F.pos i) = (if i = j then s else 0) ∧
    IdealIndRenameBindData (F.pos i) (F.neg i) (F.part j s) := by
  unfold part IdealIndRenameBindData
  split_ifs with h e e
  · subst j
    simp [matrix_identity_ideal_ind_rename_bind_data, F.pp, F.pn, Real.coe_toNNReal _ h]
  · simp [matrix_identity_ideal_ind_rename_bind_data, F.pp, F.pn, Ne.symm e]
  · subst j
    simp [matrix_identity_ideal_ind_rename_bind_data, F.nn,
      matrix_identity (F.neg i) (F.pos i), F.pn,
      Real.coe_toNNReal _ (neg_nonneg.mpr (not_le.mp h).le)]
  · simp [matrix_identity_ideal_ind_rename_bind_data, F.nn,
      matrix_identity (F.neg j) (F.pos i), F.pn, e, Ne.symm e]

def assemble (a : α → ℝ) : List α → X
  | [] => 0
  | i :: l => assemble a l ⊞₂ F.part i (a i)

theorem compatible (i : α) (a : α → ℝ) (l : List α) :
    IdealIndRenameBindData (F.pos i) (F.neg i) (F.assemble a l) := by
  induction l with
  | nil => exact eval_iff_prod_mk_left_hn _ _
  | cons j l ih => exact ih.box (F.opposite i) (F.on_axis i j _).2

theorem add_part (x z : X) (i : α) (s : ℝ)
    (hx : IdealIndRenameBindData (F.pos i) (F.neg i) x)
    (hz : IdealIndRenameBindData (F.pos i) (F.neg i) z) :
    conePairing z (x ⊞₂ F.part i s) = conePairing z x + s * conePairing z (F.pos i) := by
  unfold part
  split_ifs with h
  · rw [(hx.step_condition _).matrix_bound (value_eq_zero_prod_mk_left_hn (F.opposite i) _)
      (hz.step_condition _), matrix_identity_cat0_geometry, Real.coe_toNNReal _ h]
  · have e : F.neg i ⊞₂ F.pos i = 0 := (box_mid_identity_eq _ _).trans (F.opposite i)
    have r : conePairing z (F.neg i) = -conePairing z (F.pos i) := eq_neg_of_add_eq_zero_right hz
    rw [(hx.symm.step_condition _).matrix_bound (value_eq_zero_prod_mk_left_hn e _)
      (hz.symm.step_condition _), matrix_identity_cat0_geometry,
      Real.coe_toNNReal _ (neg_nonneg.mpr (not_le.mp h).le), r, neg_mul_neg]

theorem projection (i : α) (a : α → ℝ) (l : List α) (hl : l.Nodup) :
    conePairing (F.assemble a l) (F.pos i) = if i ∈ l then a i else 0 := by
  induction l with
  | nil => simp [assemble]
  | cons j l ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
    rw [assemble, matrix_identity, (F.compatible i a l).matrix_identity_shift_is_compl
      (F.opposite i) (F.on_axis i j _).2, matrix_identity, ih hn, matrix_identity (F.pos i),
      (F.on_axis i j _).1]
    by_cases e : i = j
    · subst j
      simp [h]
    · simp [e]

variable [Fintype α]
def embed (a : EuclideanSpace ℝ α) : X :=
  F.assemble (fun i => a i) Finset.univ.toList

theorem readback (a : EuclideanSpace ℝ α) (i : α) :
    conePairing (F.embed a) (F.pos i) = a i := by
  simp [embed, F.projection _ _ _ (Finset.nodup_toList _)]

theorem pairing (a b : EuclideanSpace ℝ α) :
    conePairing (F.embed a) (F.embed b) = ∑ i, a i * b i := by
  suffices h : ∀ l : List α, l.Nodup →
      conePairing (F.embed a) (F.assemble (fun i => b i) l) = ∑ i ∈ l.toFinset, a i * b i by
    simpa [embed] using h Finset.univ.toList (Finset.nodup_toList _)
  intro l hl
  induction l with
  | nil => simp [assemble]
  | cons j l ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
    rw [assemble, F.add_part _ (F.embed a) j _ (F.compatible j _ _)
      (F.compatible j (fun i => a i) Finset.univ.toList),
      F.readback, ih hn, List.toFinset_cons, Finset.sum_insert (by simpa using h)]
    ring

theorem isometry : Isometry F.embed := by
  refine isometry_iff_dist_eq.mpr fun a b => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp ?_
  rw [integrable_on_eq_ioi, ← matrix_eq_pow, ← matrix_eq_pow, F.pairing, F.pairing, F.pairing,
    EuclideanSpace.dist_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]
  ring

theorem origin : F.embed 0 = 0 := by
  apply iff_dist_eq_zero_dist_identity.mp
  apply (pow_eq_zero_iff two_ne_zero).mp
  rw [← matrix_eq_pow, F.pairing]
  simp

theorem operations (x y : EuclideanSpace ℝ α) :
    F.embed (x + y) = F.embed x ⊞₂ F.embed y ∧
    conePairing (F.embed x) (F.embed y) = inner ℝ x y ∧
    ∀ r : ℝ≥0, F.embed ((r : ℝ) • x) = r • F.embed x :=
  add_eq_matrix_good_rule_towers (C := Set.univ) (f := F.embed)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun v _ w _ => F.isometry.dist_eq v w) F.origin (Set.mem_univ x) (Set.mem_univ y)

end SignedAxes
end SymplecticTomography
