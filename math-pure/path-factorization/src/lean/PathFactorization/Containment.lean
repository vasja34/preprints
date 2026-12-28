module

public import PathFactorization.Cone
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.StepGt
import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.AddIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous upper cuts pass to the entire closed geodesic hull. -/
@[expose] public section
noncomputable section
namespace PathFactorization
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction
open ArithmeticProofFramework.IsCompleteCAT0 ArithmeticProofFramework.RealValuedLattice
open MeasureTheory Set L2Filtration
open scoped NNReal Classical

variable {L : Type*} [CompleteRankLattice L]

theorem step_slack (hm : totalRank L = 1) (x y : L2Filtration L) {b a : ℝ} (hb : b < a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have he := integrable_gt_rel_step_gt x y
  have hi : (∫ _ in Icc b a, rel (x.step a) (y.step b)) ≤
      ∫ t in Icc b a, rel (x.step t) (y.step t) := by
    refine setIntegral_mono_on (integrableOn_const ?_) he.integrableOn measurableSet_Icc ?_
    · finiteness
    exact fun _ h => (rel_bound_enn_real (x.anti h.2) _).trans (rel_bound _ (y.anti h.1))
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hb.le),
    smul_eq_mul] at hi
  exact hi.trans ((setIntegral_le_integral he (.of_forall fun _ => rel_nonneg _ _)).trans
    (rel_le_dist_step_gt hm x y))

theorem cut_closed (hm : totalRank L = 1) (W : L) (a : ℝ) :
    IsClosed {x : L2Filtration L | W ≤ x.step a} := by
  apply isClosed_of_closure_subset
  intro y hy
  change W ≤ y.step a
  rw [y.left a]
  refine le_iInf₂ fun b hb => a_le_b (le_of_not_gt fun hp => ?_)
  have hd := mul_pos (sub_pos.mpr (mem_Iio.mp hb)) hp
  obtain ⟨x,hx,hdx⟩ := Metric.mem_closure_iff.mp hy _ hd
  rw [dist_comm] at hdx
  exact hdx.not_ge ((mul_le_mul_of_nonneg_left
    (rel_bound_enn_real (show W ≤ x.step a from hx) _) (sub_nonneg.mpr (mem_Iio.mp hb).le)).trans
      (step_slack hm x y hb))

theorem cut_interpolates (W : L) (a : ℝ) :
    IsGeodesicallyConvex {x : L2Filtration L | W ≤ x.step a} := by
  intro x hx y hy t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    simpa [to_nn_real_identity_distance_under_scaling x y (show (0:ℝ) ∈ Icc 0 1 by simp)] using hx
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    simpa [to_nn_real_identity_distance_under_scaling x y (show (1:ℝ) ∈ Icc 0 1 by simp)] using hy
  have hn := sub_pos.mpr h'
  change W ≤ (geodesicPoint x y t).step a
  rw [to_nn_real_identity_distance_under_scaling x y ht, dist_eval_iff_eq]
  have h₁ : W ≤ ((1-t).toNNReal • x).step ((1-t)*a) := by
    rw [step_bound_in_proof (Real.toNNReal_pos.mpr hn).ne', Real.coe_toNNReal _ hn.le,
      mul_div_cancel_left₀ _ hn.ne']
    exact hx
  have h₂ : W ≤ (t.toNNReal • y).step (t*a) := by
    rw [step_bound_in_proof (Real.toNNReal_pos.mpr h).ne', Real.coe_toNNReal _ h.le,
      mul_div_cancel_left₀ _ h.ne']
    exact hy
  have hc := (le_inf h₁ h₂).trans
    (L2Filtration.IntegralMapAemeasurableTheory.step_bound_in_proof_l2_filtration _ _ _ _)
  rwa [show (1-t)*a+t*a = a by ring] at hc

variable {ι : Type*}

def meet (v : ι → L2Filtration L) (a : ℝ) : L := ⨅ i, (v i).step a

theorem containment [Nonempty ι] (hm : totalRank L = 1)
    (v : ι → L2Filtration L) (hd : 0 < depth v) (a : ℝ) :
    meet v a ≤ (direction v).step (a / depth v) := by
  have he : meet v a ≤ (foot v).step a :=
    hull_subset v (cut_closed hm _ _) (cut_interpolates _ _) (fun i => iInf_le _ i)
      (proj_membership (hull_properties v) 0)
  rw [direction, step_bound_in_proof (inv_ne_zero (Real.toNNReal_pos.mpr hd).ne'),
    NNReal.coe_inv, Real.coe_toNNReal _ hd.le, div_inv_eq_mul, div_mul_cancel₀ _ hd.ne']
  exact he

theorem meet_loss [Fintype ι] (W : L) (v : ι → L2Filtration L) (a : ℝ) :
    val W - val (meet v a) ≤ ∑ i, rel W ((v i).step a) := by
  have hi (s : Finset ι) :
      rel W (s.inf (fun i => (v i).step a)) ≤ ∑ i ∈ s, rel W ((v i).step a) := by
    induction s using Finset.induction_on with
    | empty => simp [rel_eq_zero le_top]
    | @insert i s hn ih =>
      rw [Finset.inf_insert,Finset.sum_insert hn]
      exact (rel_bound_measured_systems _ _ _).trans (add_le_add le_rfl ih)
  specialize hi Finset.univ
  rw [Finset.inf_univ_eq_iInf] at hi
  exact le_trans (sub_le_sub_left (RealValuedLattice.strict_monotone_le inf_le_right) _) hi
end PathFactorization
