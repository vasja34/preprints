-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.AddIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SlopeMonoAdjacentGeomMeanLeArithTheory

theorem tendsto_gt_adjoin_limits {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → MvPolynomialMatrix A) (β : κ → ℝ) (a : ι → MvPolynomialMatrix A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def evalIffAdjoinLimits (η : ℝ) : KroneckerMapTraceEnd := adjoinIdentity 1 (fun k => ((b k).evalIff η).up (-β k)) (fun i => ((a i).evalIff η).up (α i)) m

def adjoinIdentityEuclideanPlane (η : ℝ) : (adjoinIdentity 1 b a m).V → EuclideanPlane := (evalIffAdjoinLimits b β a α m η).y

def adjoinIdentityAdjoinLimits (η : ℝ) : ∀ v, (adjoinIdentity 1 b a m).X v → ℝ := (evalIffAdjoinLimits b β a α m η).wt

theorem eval_iff_eq_adjoin_identity (η : ℝ) :
    evalIffAdjoinLimits b β a α m η = (adjoinIdentity 1 b a m).leftInvSourceEq (adjoinIdentityEuclideanPlane b β a α m η) (adjoinIdentityAdjoinLimits b β a α m η) (adjoinIdentity 1 b a m).finsuppStrictBound := rfl

theorem adjoin_identity_identity_planar_tensor_families (x y θ : ℝ) :
    adjoinIdentityEuclideanPlane b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • adjoinIdentityEuclideanPlane b β a α m x + θ • adjoinIdentityEuclideanPlane b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : EuclideanPlane) + !₂[0, 1] = (1 - θ) • ((0 : EuclideanPlane) + !₂[0, 1]) + θ • ((0 : EuclideanPlane) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : EuclideanPlane) = (1 - θ) • (0 : EuclideanPlane) + θ • (0 : EuclideanPlane)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem adjoin_identity_identity_adjoin_limits (x y θ : ℝ) :
    adjoinIdentityAdjoinLimits b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • adjoinIdentityAdjoinLimits b β a α m x + θ • adjoinIdentityAdjoinLimits b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem eval_iff_bound (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (evalIffAdjoinLimits b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (evalIffAdjoinLimits b β a α m x).ex F 1 + θ * (evalIffAdjoinLimits b β a α m y).ex F 1 := by
  have h := KroneckerMapTraceEnd.add_le_pow_exp_mul_refl_trans_gen F (adjoinIdentity 1 b a m) (adjoinIdentityEuclideanPlane b β a α m x) (adjoinIdentityEuclideanPlane b β a α m y) (adjoinIdentityAdjoinLimits b β a α m x)
    (adjoinIdentityAdjoinLimits b β a α m y) (adjoinIdentity 1 b a m).finsuppStrictBound (adjoinIdentity 1 b a m).finsuppStrictBound hθ one_pos
  rw [← adjoin_identity_identity_planar_tensor_families, ← adjoin_identity_identity_adjoin_limits, ← add_mul, sub_add_cancel, one_mul, ← eval_iff_eq_adjoin_identity, ← eval_iff_eq_adjoin_identity, ← eval_iff_eq_adjoin_identity] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..)
    (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) (sub_add_cancel ..))

theorem adjoin_identity_eq_eval_iff (hF : F.IsPositivelyHomogeneous) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (adjoinIdentity s (fun k => ((b k).evalIff δ).up (-(s * β k))) (fun i => ((a i).evalIff δ).up (s * α i)) m).ex F s =
      (evalIffAdjoinLimits b β a α m (δ / s)).ex F 1 := by
  rw [evalIffAdjoinLimits, ← eval_iff_identity_comap_submodule F hF hs 1 1]
  simp only [TagTransposeTransposeTheory.eval_iff_identity_mv_polynomial_matrix, TagTransposeTransposeTheory.eval_iff_identity, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem exp_identity_planar_tensor_families (s G c d : ℝ) (t u : MvPolynomialMatrix A) :
    (evalEqZero s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (evalEqZero s t u).ex F G := by
  rw [← adjoin_identity_identity, ← adjoin_identity_identity, adjoin_identity_eq_exp_tag_kronecker_map]

theorem eval_iff_le_exp {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).idealMembership ≤ R)
    (ha : ∀ i, (a i).idealMembership ≤ R) (hB : ∀ k i, (evalEqZero 1 ((b k).evalIff η) ((a i).evalIff η)).ex F 1 ≤ B) :
    (evalIffAdjoinLimits b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have hradImpl (e : MvPolynomialMatrix A) (he : e.idealMembership ≤ R) (c : ℝ) : ((e.evalIff η).up c).idealMembership ≤ R :=
    (e.eval_iff_eq_mul_planar_tensor_families hη.1.le).trans_le ((mul_le_of_le_one_left e.value_nonneg_planar_tensor_families hη.2).trans he)
  rw [KroneckerMapTraceEnd.pow_identity_exp_mul_refl_trans_gen F hG one_pos, div_one]
  refine Real.rpow_le_rpow (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) ?_ hG.le
  refine (sum_bound_planar_tensor_families F zero_le_one _ _ m (fun k => hradImpl _ (hb k) _) (fun i => hradImpl _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [exp_identity_planar_tensor_families, KroneckerMapTraceEnd.pow_identity_exp_mul_refl_trans_gen F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end ArithmeticProofFramework.FlatRealization.SlopeMonoAdjacentGeomMeanLeArithTheory
