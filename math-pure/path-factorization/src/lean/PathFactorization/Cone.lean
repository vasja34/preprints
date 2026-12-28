module

public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.DistanceUnderScaling
public import ArithmeticFoundation.SubmoduleSystems.CAT0Geometry.UnivEqProj
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The hull for a simultaneous threshold does not acquire the origin by definition. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.IsCompleteCAT0
open scoped NNReal Classical

variable {E : Type*} [MetricSpace E] [IsCompleteCAT0 E]
variable {ι : Type*} (v : ι → E)

/-- An arbitrary intersection, including all closed convex supersets of the tests. -/
def hull : Set E :=
  ⋂ s : {s : Set E // IsClosed s ∧ IsGeodesicallyConvex s ∧ ∀ i, v i ∈ s}, s.val

theorem in_hull (i : ι) : v i ∈ hull v :=
  Set.mem_iInter.mpr fun s => s.property.2.2 i

theorem hull_subset {s : Set E} (h : IsClosed s) (g : IsGeodesicallyConvex s)
    (t : ∀ i, v i ∈ s) : hull v ⊆ s :=
  fun _ hx => Set.mem_iInter.mp hx ⟨s,h,g,t⟩

theorem hull_properties [Nonempty ι] : IsClosedConvexNonempty (hull v) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine IsClosedConvexNonempty.mem_i_inter (fun s => ?_) ⟨_, in_hull v i⟩
  exact ⟨s.property.1, s.property.2.1, _, s.property.2.2 i⟩

variable [RadialMetricAction E]

def foot : E := proj (hull v) 0

def depth : ℝ := radius (foot v)

def direction : E := ((depth v).toNNReal)⁻¹ • foot v

theorem unit_direction (hd : 0 < depth v) : radius (direction v) = 1 := by
  rw [direction, valuation_identity_distance_under_scaling, NNReal.coe_inv,
    Real.coe_toNNReal _ hd.le]
  exact inv_mul_cancel₀ hd.ne'

theorem pair_foot (z : E) (hd : 0 < depth v) :
    conePairing z (foot v) = depth v * conePairing z (direction v) := by
  rw [direction, matrix_identity_cat0_geometry, NNReal.coe_inv, Real.coe_toNNReal _ hd.le,
    ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]

def clears (z : E) (a : ℝ) := ∀ i, a ≤ conePairing z (v i)

def scores (paths : Set E) : Set ℝ :=
  {a | ∃ z ∈ paths, radius z = 1 ∧ clears v z a}

variable [Nonempty ι]

theorem projection_bound (i : ι) : depth v ^ 2 ≤ conePairing (foot v) (v i) := by
  have hp := (proj_le_dist (hull_properties v) 0).2 _ (in_hull v i)
  change dist 0 (foot v) ^ 2 + dist (foot v) (v i) ^ 2 ≤ dist 0 (v i) ^ 2 at hp
  rw [dist_comm 0 _, dist_comm 0 _] at hp
  unfold depth conePairing radius
  linarith

theorem direction_clears (hd : 0 < depth v) : clears v (direction v) (depth v) := by
  intro i
  have h := projection_bound v i
  rw [matrix_identity, pair_foot v _ hd, matrix_identity (v i)] at h
  exact (mul_le_mul_iff_right₀ hd).mp (by simpa [sq] using h)

theorem clears_foot {z : E} {a : ℝ} (ha : clears v z a) : a ≤ conePairing z (foot v) := by
  have hc : Continuous (conePairing z) := continuous_gt_matrix.comp
    (continuous_const (y := z) |>.prodMk continuous_id)
  have hu : IsGeodesicallyConvex {x : E | a ≤ conePairing z x} := by
    intro x hx y hy t ht
    exact (show a ≤ (1-t)*conePairing z x + t*conePairing z y by
      have p := mul_le_mul_of_nonneg_left (show a ≤ conePairing z x from hx) (sub_nonneg.mpr ht.2)
      have q := mul_le_mul_of_nonneg_left (show a ≤ conePairing z y from hy) ht.1
      linarith).trans (matrix_in_proof_distance_under_scaling z x y t ht)
  exact hull_subset v (isClosed_le continuous_const hc) hu ha
    (proj_membership (hull_properties v) 0)

theorem ambient_bound {z : E} {a : ℝ} (hz : radius z = 1) (ha : clears v z a) :
    a ≤ depth v := by
  have h := matrix_le_mul z (foot v)
  rw [hz, one_mul] at h
  exact (clears_foot v ha).trans ((le_abs_self _).trans h)

theorem quadratic_bound {z : E} {a : ℝ} (hd : 0 < depth v)
    (hz : radius z = 1) (ha : clears v z a) :
    a ≤ depth v * (1 - dist z (direction v) ^ 2 / 2) := by
  have h := clears_foot v ha
  rw [pair_foot v z hd, conePairing, hz, unit_direction v hd] at h
  linarith

theorem direction_fixed {f : E → E} (hf : Isometry f) (hs : ∀ a : ℝ≥0, ∀ x, f (a • x) = a • f x)
    (h : ∀ i, f (v i) = v i) : f (direction v) = direction v := by
  have hfix : foot v ∈ {x | f x = id x} :=
    hull_subset v (isClosed_eq hf.continuous continuous_id)
      (mem_set_of_eq_metric_space_eq hf isometry_id) h (proj_membership (hull_properties v) 0)
  rw [direction, hs, show f (foot v) = foot v from hfix]

end PathFactorization
