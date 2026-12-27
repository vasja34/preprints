-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices

@[expose] public section

open Matrix Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {M N : SubmoduleSystem.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem mul_identity_comap_submodule_eq_direct_sum (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (det_ne_zero_trunc_comap_eq q U).map p = det_ne_zero_trunc_comap_eq (p * q) U := by
  unfold det_ne_zero_trunc_comap_eq
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.sub_direct_sum_submodules p) (Sub.sub_eq_bot_submodule_system p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.h_identity p _ (U i)

theorem matrix_identity_function (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    det_ne_zero_trunc_comap_eq (fromCols q q') (Sum.elim U U') = det_ne_zero_trunc_comap_eq q U ⊔ det_ne_zero_trunc_comap_eq q' U' := by
  unfold det_ne_zero_trunc_comap_eq
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem matrix_identity_preorder_block_theory [DecidableEq κ] (K : κ → M.Sub Unit) :
    det_ne_zero_trunc_comap_eq (1 : Matrix κ κ ℚ) K = mvPolynomialIffEval (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [Matrix.one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [Matrix.one_apply, h]
  · refine univ_le_b (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.columnImage (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem comap_submodule_eq_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (mvPolynomialIffEval p K).comap q = mvPolynomialIffEval (p * q) K := by
  unfold mvPolynomialIffEval
  rw [Finset.apply_inf_eq_inf_comp (Sub.comap q) (Sub.comap_submodule_identity_order_on_submodules q) (Sub.comap_top_subspace q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.comap_eq_v _ q (K i)

theorem app_identity_tagged_functional_realization (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (det_ne_zero_trunc_comap_eq q U) = det_ne_zero_trunc_comap_eq q (φ.app Unit ∘ U) := by
  unfold det_ne_zero_trunc_comap_eq
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.app_map _ _

theorem app_identity_product_submodules (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (mvPolynomialIffEval p K) = mvPolynomialIffEval p (φ.app Unit ∘ K) := by
  unfold mvPolynomialIffEval
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.app_comap _ _

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
