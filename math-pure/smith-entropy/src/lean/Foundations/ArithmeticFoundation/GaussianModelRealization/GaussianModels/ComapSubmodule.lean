-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.CardEqLinearMap

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub PreorderSubMonotoneTagData

variable {C R : Type} {r r' : CardMonoCondition C R} {ρ : PreorderSubMonotoneTagData r} {ρ' : PreorderSubMonotoneTagData r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def ReadCondition (k₀ : Tag R) (W : SubReadSurjReadData ρ.M A B) (W' : SubReadSurjReadData ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_identity_comap_submodule (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (low_bound ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : SubReadSurjReadData ρ.M A B} {W' : SubReadSurjReadData ρ'.M A' B'}

namespace ReadCondition

theorem rel_identity_comap_submodule (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  rw [W.rel_identity_le_length_append_of_length_eq_zero ι _ _ h₁ h₂ h₃ h₄, W'.rel_identity_le_length_append_of_length_eq_zero ι _ _ h₁' h₂' h₃' hPowDvdAdd,
    SubInfinitePlaceBasicTagCases.ideal_identity_reindex (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem submodule_eq_top {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') : ReadCondition k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.hTBound ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' hPowDvdAdd, W'.hTBound ι _ _ h₁' h₂' h₃' hPowDvdAdd⟩

theorem degree_of_le_n {S S' T T'} (h : ReadCondition k₀ W W' ι S S') (h₀ : ReadCondition k₀ W W' ι T T') : ReadCondition k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.read_identity ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.read_identity ι _ _ h₁' h₂' h₃' hPowDvdAdd⟩
end ReadCondition

structure SrcSubMembershipConstSrcData (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace SrcSubMembershipConstSrcData
variable {c₀ : Tag C} (L : SrcSubMembershipConstSrcData c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : ReadCondition k₀ W W' ι S S') : ReadCondition k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low_identity_comap_submodule, low_identity_comap_submodule, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((mono_identity t h₂).trans (arithmetic_action_sum_mem_le t A)) (span_bound_left L.le),
    W.matrixSubReindex t X h₁ h₂⟩, le_sup_right, sup_le ((mono_identity t h₂').trans (arithmetic_action_sum_mem_le t A')) (span_bound_left L.le'),
    W'.matrixSubReindex t X' h₁' h₂'⟩

theorem read_condition_comap_submodule : ReadCondition k₀ W W' Unit ⊤ ⊤ := by
  have hc := SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : CardMonoCondition C R} (σ : PreorderSubMonotoneTagData s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [top_identity_comap_submodule_eq_direct_sum, inf_top_eq, SubmoduleSystem.Sub.matrix_eq_s, low_identity_comap_submodule, n_identity, e, matrix_identity_preorder_block_theory, matrix_identity_support_le_card] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(n_identity B).le.trans L.le, (n_identity A).ge, (congrArg _ (n_identity A).symm).trans (W.hReadEqTop _)⟩,
    (n_identity B').le.trans L.le', (n_identity A').ge, (congrArg _ (n_identity A').symm).trans (W'.hReadEqTop _)⟩

theorem number_field_eq_one (ι : Type) [Fintype ι] : ReadCondition k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.read_condition_comap_submodule
  have e : ∀ (M : SubmoduleSystem.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (comap_submodule_iff_s_identity.2 (comap_submodule_eq_top _).ge)
  rwa [e, e] at h

theorem read_condition_sup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, ReadCondition k₀ W W' ι (S j) (S' j)) : ReadCondition k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.number_field_eq_one ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).submodule_eq_top ih

theorem det_ne_zero_trunc_comap_eq (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, ReadCondition k₀ W W' Unit (U i) (U' i)) : ReadCondition k₀ W W' μ (det_ne_zero_trunc_comap_eq q U) (det_ne_zero_trunc_comap_eq q U') :=
  L.read_condition_sup univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : ReadCondition k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.det_ne_zero_trunc_comap_eq (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.read_condition_comap_submodule
  rwa [matrix_identity_preorder_block_theory, matrix_identity_preorder_block_theory, matrix_identity_support_le_card, matrix_identity_support_le_card, sub_eq_top_left, sub_eq_top_left] at h

theorem comap_submodule (t : Matrix κ ι ℚ) {T T'} (h : ReadCondition k₀ W W' κ T T') : ReadCondition k₀ W W' ι (T.comap t) (T'.comap t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.rel_identity_le_length_append_of_length_eq_zero ι _ _ (span_bound_left L.le) le_rfl h₁ h₂, e]; exact W.N.rel_eq_zero_of_le le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.rel_identity_le_length_append_of_length_eq_zero ι _ _ (span_bound_left L.le') le_rfl h₁' h₂', e']; exact W'.N.rel_eq_zero_of_le le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hPowDvdAdd, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (comap_submodule_iff_s_identity.1 ((arithmetic_action_sum_mem_le t B).trans h₃)), inf_le_left, W.matrixSubTaggedFunctionalRealization t Y h₃ h₄⟩,
    le_inf h₁' (comap_submodule_iff_s_identity.1 ((arithmetic_action_sum_mem_le t B').trans h₃')), inf_le_left, W'.matrixSubTaggedFunctionalRealization t Y' h₃' hPowDvdAdd⟩

theorem read_condition_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, ReadCondition k₀ W W' ι (S j) (S' j)) : ReadCondition k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).degree_of_le_n ih

theorem mv_polynomial_iff_eval (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, ReadCondition k₀ W W' Unit (K k) (K' k)) : ReadCondition k₀ W W' μ (mvPolynomialIffEval p K) (mvPolynomialIffEval p K') :=
  L.read_condition_inf univ fun k => L.comap_submodule _ (h k)

theorem single_identity_comap_submodule {S S' T T'} (hS : ReadCondition k₀ W W' ι S S') (hT : ReadCondition k₀ W W' κ T T') :
    ReadCondition k₀ W W' (ι × κ) (S.rectProd T) (S'.rectProd T') := by
  rw [single_identity_identity_left, single_identity_identity_left]
  exact (L.read_condition_inf univ fun _ => L.comap_submodule _ hS).degree_of_le_n (L.read_condition_inf univ fun _ => L.comap_submodule _ hT)

theorem rel_identity_comap_submodule {S S'} (h : ReadCondition k₀ W W' ι S S') : FiniteMassSubmoduleSystem.rank S = FiniteMassSubmoduleSystem.rank S' := by
  rw [FiniteMassSubmoduleSystem.rank, FiniteMassSubmoduleSystem.rank, h.rel_identity_comap_submodule L.hN (L.number_field_eq_one ι)]

theorem log_eq_exp {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', ReadCondition k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : SubSumMatrixCases 𝒰 ι S) :
    ∃ S', ReadCondition k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = FlatRealization.det_ne_zero_trunc_comap_eq q U') ∨ ∃ p, S' = FlatRealization.mvPolynomialIffEval p U') := by
  obtain ⟨κ, _, U, hU, hform⟩ := sub_eq_bot_left hS
  have : ∀ k, ∃ U', ReadCondition k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.read_condition_comap_submodule, ht⟩
    · exact ⟨⊥, h ▸ L.number_field_eq_one Unit, hb⟩
  choose U' hU' hQ using this
  rcases hform with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.det_ne_zero_trunc_comap_eq q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.mv_polynomial_iff_eval p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end SrcSubMembershipConstSrcData

theorem le_sup_right_le_rfl_le (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b ∧ ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.is_glb_eq_mul k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.is_glb_eq_mul k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem SrcSubMembershipConstSrcData.aeval_eq_range {γ : ℝ → C} {c : ℝ} (L : SrcSubMembershipConstSrcData ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    ReadCondition k₀ W W' Unit (W.read Unit (ρ.aevalEqRange k₀ γ c b)) (W'.read Unit (ρ'.aevalEqRange k₀ γ c b)) := by
  refine ⟨_, _, ρ.read_gt ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [n_identity]
  · rw [L.hB]; exact (le_sup_right_le_rfl_le ρ k₀ γ c b).1
  · rw [L.hA]; exact (le_sup_right_le_rfl_le ρ k₀ γ c b).2
  · rw [L.hB']; exact (le_sup_right_le_rfl_le ρ' k₀ γ c b).1
  · rw [L.hA']; exact (le_sup_right_le_rfl_le ρ' k₀ γ c b).2

end ArithmeticProofFramework.FlatRealization.TagReadTheory
