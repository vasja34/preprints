-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.Left
public import ArithmeticFoundation.GaussianModelRealization.TaggedFunctionalRealization.Reindex

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section logPos
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B) (hBA : B ≤ A)
include hBA

theorem read_eq_rel_card_eq_linear_map {S : M.toSubmoduleSystem.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FiniteMassSubmoduleSystem.rank (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FiniteMassSubmoduleSystem.rank, ← W.hReadEqBot, W.rel_identity_le_length_append_of_length_eq_zero μ S _ hB hA le_rfl (span_bound_left hBA)]

theorem read_eq_scalar_column_image (v : μ → ℚ) {U : M.toSubmoduleSystem.Sub Unit} (hU : U ≤ A) :
    W.read μ (columnImage v U ⊔ pow μ B) = columnImage v (W.read Unit (U ⊔ B)) := by
  have h := W.matrixSubReindex (fun i (_ : Unit) => v i) (U ⊔ B) ((n_identity B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (n_identity A).ge)
  have e : columnImage v (U ⊔ B) ⊔ pow μ B = columnImage v U ⊔ pow μ B := by
    rw [scalar_column_image_identity, sup_assoc, sup_eq_right.2 (scalar_column_image_bound v B)]
  exact (congrArg _ e.symm).trans h

theorem read_identity_card_eq_linear_map (q : Matrix μ ι ℚ) {U : ι → M.toSubmoduleSystem.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (det_ne_zero_trunc_comap_eq q U ⊔ pow μ B) = det_ne_zero_trunc_comap_eq q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, columnImage (fun m => q m i) (U i) ≤ pow μ A := fun i => (scalar_column_image_bound _ _).trans (span_bound_left (hU i))
  unfold det_ne_zero_trunc_comap_eq
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.hReadEqBot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.hTBound μ _ _ le_sup_right
      (sup_le (hle i) (span_bound_left hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (span_bound_left hBA)), ih,
      read_eq_scalar_column_image W hBA _ (hU i)]

theorem read_identity_gaussian_models (p : Matrix κ μ ℚ) {K : κ → M.toSubmoduleSystem.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ mvPolynomialIffEval p K) = mvPolynomialIffEval p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).comap fun _ m => p k m := fun k =>
    comap_submodule_iff_s_identity.1 ((arithmetic_action_sum_mem_le _ B).trans ((n_identity B).le.trans (hB k)))
  unfold mvPolynomialIffEval
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.hReadEqTop μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_identity μ _ _
      (le_inf (span_bound_left hBA) (hle k)) inf_le_left (le_inf (span_bound_left hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.matrixSubTaggedFunctionalRealization _ _ ((n_identity B).le.trans (hB k)) ((hA k).trans (n_identity A).ge))
end logPos

def subMembership {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section readInProof
variable {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) {c₀ : C} {r₀ : R}

theorem le_rfl_card_eq_linear_map (u : C) : r.TagMatrixCondition u u := fun _ _ _ _ => le_rfl
theorem le_rfl_gaussian_models (τ : R) : r.TagMatrixConditionTagPreorder τ τ := fun _ _ _ _ => le_rfl

theorem rel_identity_card_eq_linear_map [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (det_ne_zero_trunc_comap_eq q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, matrix_identity_support_le_card] at h

theorem le_sup_mem_univ_le_read_gt (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_bound (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem low_bound_sup_le_sup_left_le {u : C} (h : r.TagMatrixCondition u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.low_bound_reindex h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_bound ρ (fun _ : Unit => k₀) ()) _)

theorem arithmetic_action_membership_card_eq_linear_map (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (det_ne_zero_trunc_comap_eq q (ρ.U ∘ a)).1) : (fun _ => arithmeticAction _ p x k) ∈ (ρ.high a).1 :=
  aeval_mem_submodule_fix_sub.1 (arithmetic_action_sum_mem_le p _ ⟨x, b_bound_span_bound_le q (le_sup_mem_univ_le_read_gt ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.TagMatrixCondition (a i) c₀) (hb : ∀ k, r.TagMatrixConditionTagPreorder (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem sub_membership_bound_card_eq_linear_map :
    det_ne_zero_trunc_comap_eq q (ρ.U ∘ subMembership 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b) := fun x hx =>
  sub_iff_comap_submodule_eq_direct_sum.2 fun k => ρ.tag_is_glb_le (hb k) 0 (subMembership 0 a)
    ⟨aeval_mem_submodule_fix_sub.1 (arithmetic_action_sum_mem_le p _ ⟨x, hx.2, rfl⟩) k, arithmetic_action_membership_card_eq_linear_map ρ _ q p k hx.1⟩

include hb in
theorem sub_membership_identity_card_eq_linear_map [DecidableEq μ] :
    r.N (subMembership 0 b) (subMembership 0 a) (p * q) +
      ρ.M.rel (det_ne_zero_trunc_comap_eq q (ρ.U ∘ subMembership 0 a) ⊓ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q := by
  have h₀ := sub_membership_bound_card_eq_linear_map ρ (a := a) hb q p
  rw [← ρ.rel_eq, show subMembership 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← rel_identity_card_eq_linear_map ρ,
    ← ρ.M.rel_inf (det_ne_zero_trunc_comap_eq q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_inf]
  congr 1
  refine ρ.M.rel_identity_anti (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem sub_membership_identity_card_eq_linear_map_gaussian_models :
    (det_ne_zero_trunc_comap_eq q (ρ.U ∘ subMembership 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ mvPolynomialIffEval p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      det_ne_zero_trunc_comap_eq q (ρ.U ∘ subMembership 0 a) ⊓ mvPolynomialIffEval p (ρ.K ∘ subMembership 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    sub_iff_comap_submodule_eq_direct_sum.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aeval_mem_submodule_fix_sub.1 (arithmetic_action_sum_mem_le p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine a_eq_b fun x => and_congr_right fun hx => sub_iff_comap_submodule_eq_direct_sum.trans (Iff.trans (forall_congr' fun k => ?_) sub_iff_comap_submodule_eq_direct_sum.symm)
  have hy := arithmetic_action_membership_card_eq_linear_map ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => arithmeticAction _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := add_iff_s_identity.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.tag_is_glb_le (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (subMembership 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a) :=
      Finset.sup_le fun i _ => le_sup_mem_univ_le_read_gt ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a)) (some i)
    have h₂ := le_sup_mem_univ_le_read_gt ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (subMembership 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (subMembership 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.low_bound_reindex (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := add_iff_s_identity.1 (h₁ hy)
    refine add_iff_s_identity.2 ⟨u, ⟨hu, ?_⟩, z, low_bound ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (low_bound ρ β false hz)

abbrev AddMonoidAlgebraCondition (c₀ : C) (r₀ : R) := SubReadSurjReadData ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : AddMonoidAlgebraCondition ρ c₀ r₀)

def evalDistinct (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def cardEqLinearMap (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem eval_distinct_eq_top : evalDistinct W c₀ = ⊤ := by rw [evalDistinct, ← W.hReadEqTop Unit, n_identity]

theorem bot_identity_card_eq_linear_map : cardEqLinearMap W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (n_identity _).symm)).trans (W.hReadEqBot Unit)

include ha hb in
theorem eval_distinct_sub_membership_card_eq_linear_map :
    FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q (fun i => evalDistinct W (a i)) ⊓ mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) =
      r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q - r.N (subMembership 0 b) (subMembership 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ subMembership 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => low_bound_sup_le_sup_left_le ρ (ha i) 0 _
  have hX := sup_le (b_bound_span_bound_le q hU) (span_bound_left le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPolynomialIffEval p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    sub_iff_comap_submodule_eq_direct_sum.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (aeval_mem_submodule_fix_sub.1 (arithmetic_action_sum_mem_le p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read_identity_card_eq_linear_map W le_sup_right q hU
  have h₂ := read_identity_gaussian_models W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := sub_membership_identity_card_eq_linear_map ρ (a := a) hb q p
  unfold evalDistinct cardEqLinearMap
  erw [← h₁]
  rw [← h₂, ← W.read_identity μ _ _ le_sup_right hX (le_inf (span_bound_left le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, sub_membership_identity_card_eq_linear_map_gaussian_models ρ ha hb, read_eq_rel_card_eq_linear_map W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.rel_identity, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem eval_distinct_sub_membership : FiniteMassSubmoduleSystem.rank (M := W.N) (det_ne_zero_trunc_comap_eq q fun i => evalDistinct W (a i)) = r.N (subMembership 0 fun _ => r₀) (subMembership 0 a) q := by
  have h := eval_distinct_sub_membership_card_eq_linear_map (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [top_identity_comap_submodule_eq_direct_sum, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem sub_membership_matrix [DecidableEq μ] : FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k)) =
    r.N (subMembership 0 fun _ => r₀) (subMembership 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (subMembership 0 b) (subMembership 0 fun _ => c₀) p := by
  have h := eval_distinct_sub_membership_card_eq_linear_map (a := fun _ : μ => c₀) (fun _ => le_rfl_card_eq_linear_map c₀) hb 1 p W
  rwa [eval_distinct_eq_top, matrix_identity_preorder_block_theory, matrix_identity_support_le_card, sub_eq_top_left, top_inf_eq, Matrix.mul_one] at h
end readInProof

end ArithmeticProofFramework.FlatRealization.TagReadTheory
