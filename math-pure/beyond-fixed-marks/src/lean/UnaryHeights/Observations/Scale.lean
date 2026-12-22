module

public import UnaryHeights.Observations.Algebra

@[expose] public section

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore RankComparison MinimalSystems LocalExtensions CoveredGeometry Filter Topology
open scoped ENNReal NNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
set_option maxHeartbeats 1600000
variable {A B : ArithmeticGaussianGeometry} {p : Nat.Primes} {i k : Type} [Fintype i] [Fintype k]

theorem gap {T : ClosedSubmoduleSystem} {Z : T.Sub i} (z : Z ∈ T.L i) (r s : ℝ) :
    T.rel (T.scale r Z) (T.scale s Z) = ENNReal.ofReal ((s-r)*Fintype.card i) := by
  rcases le_total r s with h|h
  · rw [← ENNReal.ofReal_toReal (rel_distinct_s_membership (h_s_tendsto_mem r z) (h_s_tendsto_mem s z)),
      rel_identity_unit_translation (h_s_tendsto_mem r z) (h_s_tendsto_mem s z),sup_eq_left.mpr (sub_add_cancel_sub_nonneg_le h (T.L_le_C _ z)),
      integral_identity_identity_range_gt_rel r z,integral_identity_identity_range_gt_rel s z]
    congr 1
    ring
  · rw [T.rel_eq_zero_of_le (sub_add_cancel_sub_nonneg_le h (T.L_le_C _ z)),
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))]

theorem continuous_scale {T : ClosedSubmoduleSystem} {Z : T.Sub i} (z : Z ∈ T.L i)
    {s : ℝ} {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => T.scale (u n) Z) atTop (𝓝 (T.scale s Z)) := by
  apply EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr
  simp only [gap z]
  have c : Continuous (fun r : ℝ => ENNReal.ofReal ((s-r)*Fintype.card i) +
      ENNReal.ofReal ((r-s)*Fintype.card i)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.sub continuous_id).mul continuous_const)).add
      (ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).mul continuous_const))
  simpa only [Function.comp_def,sub_self,zero_mul,ENNReal.ofReal_zero,add_zero] using
    (c.tendsto s).comp l

namespace Both
variable {X X' : (place A p).Sub i} {Y Y' : (place B p).Sub i}
variable {U : (place A p).Sub k} {V : (place B p).Sub k}

theorem scale (h : Both A B p X Y) (s : ℝ) :
    Both A B p ((place A p).scale s X) ((place B p).scale s Y) := by
  obtain ⟨u,m,t⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast s)
  choose q e using m
  have v : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 s) := t.congr (fun n => (e n).symm)
  exact lim (fun n => h.move (q n)) (continuous_scale h.lat v) (continuous_scale h.flip.lat v)

theorem tube (h : Both A B p X Y) (s : ℝ) :
    Both A B p ((place A p).subInProof s X) ((place B p).subInProof s Y) :=
  h.sup ((base A B p i).scale s)
end Both

theorem image_tube {T : ClosedSubmoduleSystem} (Z : T.Sub i) (t : Matrix k i ℤ) (r : ℝ) :
    T.subInProof r (Z.map t) = (T.subInProof r Z).map t ⊔ T.scale r (T.o.pow k) := by
  unfold subInProof
  rw [sub_direct_sum_submodules,sup_assoc,← map_matrix_eq_units r _ h_ss_identity_mem,
    sup_eq_right.mpr ((monotone_in_proof r (T.map_mem_C t _ h_ss_identity_mem) h_ss_identity_mem).mpr (Sub.arithmetic_action_sum_mem_le t _))]

end HeightTest
