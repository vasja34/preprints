-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.DataAt
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ElimBlankElim

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory

def bound (h s L p : ℝ) (n : ℕ) (R G bs discriminantDeriv : ℝ) : ℝ :=
  (SubringIsomorphic.add_bound_transfer R G ^ 2) ^ (n + 1) * (Real.exp (h * Real.log (n + 1) / G) *
    (bs ^ (s / G) + Real.exp (h * Real.log p / G) * Real.exp ((s - h) * L / G)) +
      2 * (discriminantDeriv ^ (h / G) * Real.exp ((s - h) * L / G)))

theorem exp_le_bound (F : Flat) {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Nonempty A]
    [Nonempty ρ] (a : ι → MvPolynomialMatrix A) (v : Matrix ρ ι ℚ) {h s R G p c c' : ℝ} (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R)
    (ha : ∀ i, (a i).idealMembership ≤ R) (hG : s + Real.pi * R ≤ G) (hp : 0 < p) (hc : c = 0) (hc' : c' = 0)
    {a' : ι ⊕ ρ → MvPolynomialMatrix A} (ha' : ∀ j, (elimElimBlankElim ρ a j).ZXCondition (a' j))
    (hY : (adjoinIdentity h (cardOrderEmbOfFin ρ A c) a' (Matrix.fromCols v 1)).ex F h ≤ (adjoinIdentity h (cardOrderEmbOfFin ρ A c) a v).ex F h + p)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card ρ) / G) ≤
      bound h s (Real.log (Fintype.card ρ)) p n R G ((adjoinIdentity s (cardOrderEmbOfFin ρ A c') a v).ex F s)
        ((adjoinIdentity h (cardOrderEmbOfFin ρ A c) a v).ex F h) := by
  have hG0Impl : 0 < G := by nlinarith [Real.pi_pos]
  set Λ := Real.log (Fintype.card A) with hΛ
  set L := Real.log (Fintype.card ρ) with hL
  have hK : Real.log (Fintype.card (ρ × A)) = L + Λ := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul] <;> exact_mod_cast Fintype.card_ne_zero
  have hg : (subringElimBlank a v).ex F h h h ≤ (aevalIdentityElimBlankElim a v).ex F h h h + Real.exp (h * (Real.log p + Λ) / h) := by
    have h1 := ((matrix_comap_submodule (fun _ => MvPolynomialMatrix.ZXCondition.refl_impl _) ha' _).sum_le_card F hh).trans hY
    rw [adjoin_identity_eq_exp_elim_blank_elim _ _ _ F hc hh, adjoin_identity_eq_exp_elim_blank_elim _ _ _ F hc hh, ← hΛ, neg_div, mul_div_cancel_left₀ _ hh.ne'] at h1
    rw [mul_div_cancel_left₀ _ hh.ne', Real.exp_add, Real.exp_log hp]
    refine ((rec_z_mod_zx_condition h a v h).sum_le_card F hh).trans (le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.exp_pos (-Λ)))
    rw [mul_add, mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have key := SubringIsomorphic.data_at (Y := subringElimBlank a v) (J := Sum.inl) (subring_submodule_membership a v) hg hh hs hR
    (fun l => ((a l.1).norm_bound_in_proof_comap_submodule l.2).trans (ha l.1)) hG n
  rw [inl_eq_aeval_identity, hK] at key
  have e1 := adjoin_identity_eq_exp_elim_blank_elim s a v F hc' hG0Impl
  have e2 := adjoin_identity_eq_exp_elim_blank_elim h a v F hc hG0Impl
  rw [KroneckerMapTraceEnd.pow_identity_exp_mul_refl_trans_gen F (hh.trans_le hs) hG0Impl, ← hΛ] at e1
  rw [KroneckerMapTraceEnd.pow_identity_exp_mul_refl_trans_gen F hh hG0Impl, ← hΛ] at e2
  have e3Impl := SubringIsomorphic.rec_z_mod_le_rfl_le F (aevalIdentityElimBlankElim a v) h s s hG0Impl
  rw [bound, e1, e2]
  have f1 : Real.exp (s * (L + Λ) / G) * Real.exp (-(s * Λ) / G) = Real.exp (s * L / G) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp ((s - h) * (L + Λ) / G) * Real.exp (-(s * Λ) / G) =
      Real.exp (-(h * Λ) / G) * Real.exp ((s - h) * L / G) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have f3Impl : Real.exp (h * (Real.log p + Λ) / G) * Real.exp (-(h * Λ) / G) = Real.exp (h * Real.log p / G) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← f1, ← f3Impl, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right key (Real.exp_pos _).le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  have e4 := mul_le_mul_of_nonneg_left e3Impl
    (mul_pos (Real.exp_pos (h * Real.log (n + 1) / G)) (Real.exp_pos (-(s * Λ) / G))).le
  linear_combination e4 + (Real.exp (h * Real.log (n + 1) / G) * Real.exp (h * (Real.log p + Λ) / G) +
    2 * (aevalIdentityElimBlankElim a v).ex F h h G) * f2

theorem tendsto_gt_log_bound {S : Type} {𝒰 : Filter S} {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (L p : ℝ) (n : ℕ)
    {R G bs discriminantDeriv : S → ℝ} {AnalyticAtConditionBound discriminantDerivTendsto : ℝ} (hR : Tendsto R 𝒰 (𝓝 0)) (hG : Tendsto G 𝒰 (𝓝 s)) (hbs : Tendsto bs 𝒰 (𝓝 AnalyticAtConditionBound))
    (tendstoBound : Tendsto discriminantDeriv 𝒰 (𝓝 discriminantDerivTendsto)) :
    Tendsto (fun σ => bound h s L p n (R σ) (G σ) (bs σ) (discriminantDeriv σ)) 𝒰 (𝓝 (bound h s L p n 0 s AnalyticAtConditionBound discriminantDerivTendsto)) := by
  have hexpImpl : ∀ c : ℝ, Tendsto (fun σ => Real.exp (c / G σ)) 𝒰 (𝓝 (Real.exp (c / s))) := fun c =>
    (tendsto_const_nhds.div hG hs.ne').rexp
  have hFinrankIdentityBound : Tendsto (fun σ => SubringIsomorphic.add_bound_transfer (R σ) (G σ)) 𝒰 (𝓝 (SubringIsomorphic.add_bound_transfer 0 s)) :=
    (((hR.const_mul _).mul_const _).div hG hs.ne').rexp
  have h1 := hbs.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hs hs))
  have h2 := tendstoBound.rpow (tendsto_const_nhds.div hG hs.ne') (.inr (div_pos hh hs))
  exact ((hFinrankIdentityBound.pow 2).pow _).mul
    (((hexpImpl _).mul (h1.add ((hexpImpl _).mul (hexpImpl _)))).add ((h2.mul (hexpImpl _)).const_mul 2))

theorem pow_bound_in_proof_bound {h s ϱ p AnalyticAtConditionBound discriminantDerivTendsto : ℝ} (hh : 0 < h) (hs : 0 < s) (hLamBoundBound : 0 < ϱ) (hp : 0 < p)
    (H : ∀ n : ℕ, Real.exp (h * Real.log (n + 1) / s) * Real.exp (s * Real.log ϱ / s) ≤
      bound h s (Real.log ϱ) p n 0 s AnalyticAtConditionBound discriminantDerivTendsto) : ϱ ≤ AnalyticAtConditionBound + ϱ ^ (1 - h / s) * p ^ (h / s) := by
  have e1 : Real.exp (s * Real.log ϱ / s) = ϱ := by rw [mul_div_cancel_left₀ _ hs.ne', Real.exp_log hLamBoundBound]
  have e2 : Real.exp (h * Real.log p / s) = p ^ (h / s) := by rw [Real.rpow_def_of_pos hp]; congr 1; ring
  have e3Impl : Real.exp ((s - h) * Real.log ϱ / s) = ϱ ^ (1 - h / s) := by
    rw [Real.rpow_def_of_pos hLamBoundBound]; congr 1; field_simp
  have e4 : SubringIsomorphic.add_bound_transfer 0 s = 1 := by simp [SubringIsomorphic.add_bound_transfer]
  simp only [bound, e1, e2, e3Impl, e4, one_pow, one_mul, div_self hs.ne', Real.rpow_one] at H
  have hx : Tendsto (fun n : ℕ => Real.exp (h * Real.log (n + 1) / s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop hh).atTop_div_const hs)
  by_contra! hlt
  obtain ⟨n, hn⟩ := ((hx.atTop_mul_const (sub_pos.2 hlt)).eventually_gt_atTop
    (2 * (discriminantDerivTendsto ^ (h / s) * ϱ ^ (1 - h / s)))).exists
  nlinarith [H n]

theorem x_le_pow_bound {x y c D e : ℝ} (he : 0 < e) (H : ∀ p, D < p → x ≤ y + c * p ^ e) : x ≤ y + c * D ^ e := by
  have h1 : Tendsto (fun p : ℝ => y + c * p ^ e) (𝓝[>] D) (𝓝 (y + c * D ^ e)) :=
    (((Real.continuousAt_rpow_const D e (.inr he.le)).tendsto.const_mul c).const_add y).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
