-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.IsLeftSumBool

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.SubringIsomorphic
variable {H : PostCarrierPostNode} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def symDistinct (K : Type) [Fintype K] (P : SubringIsomorphic H K') : SubringIsomorphic H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def intermediateFieldGt (Y : SubringIsomorphic H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : SubringIsomorphic H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem sym_distinct_ite_ne_right_iff_reducible (P P' : SubringIsomorphic H K') : ((P ⊞ P').symDistinct K).MeasureSubgroupEquivCondition (P.symDistinct K ⊞ P'.symDistinct K) := by
  refine .ite_mul_ite_ne_right_iff id (fun b => b.1.1.map (fun c => ((c, b.1.2), b.2)) fun c => ((c, b.1.2), b.2)) ?_ fun _ => le_rfl
  rintro (a | a) ⟨⟨b | b, k'⟩, k''⟩ <;> funext k x <;> simp

variable (Y : SubringIsomorphic H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def triImpl : SubringIsomorphic H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.symDistinct K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.intermediateFieldGt J).symDistinct K).T i b
  w := Sum.elim Y.w (Y.intermediateFieldGt J).w

theorem tri_sym_distinct : (triImpl Y J).MeasureSubgroupEquivCondition (Y.symDistinct K ⊞ Y.intermediateFieldGt J) := by
  classical
  refine ⟨Sum.elim (fun a => Sum.elim (fun a' => if a' = a then 1 else 0) 0)
      fun i => Sum.elim (fun a' => if a' = J i then 1 else 0) fun i' => if i' = i then -1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b then if c.1.2 = c.2 then 1 else 0 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0, ?_, ?_⟩
  · intro a b k x
    simp only [Fintype.sum_sum_type]
    rcases a with a | a <;> rcases b with b | b
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
    · simp [Fintype.sum_prod_type]
    · simp [-mul_ite]
  · rintro (a | i) (a' | i') h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact absurd rfl h
    · exact (congrArg Y.w (ite_ne_right_iff.1 h).1).ge
    · exact (congrArg (Y.intermediateFieldGt J).w (ite_ne_right_iff.1 h).1).ge

variable {F : Flat} {h s G : ℝ}

theorem sym_distinct_tri (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.intermediateFieldGt J).symDistinct K) (triImpl Y J) := by
  intro Z
  let α : (triImpl Y J ⊞ Z).O → ℕ := Sum.elim (Sum.elim 1 0) 1
  let β : (triImpl Y J ⊞ Z).Z → ℕ := Sum.elim (Sum.elim 0 1) 0
  rw [one_mul]
  refine le_trans (MeasureSubgroupEquivCondition.sum_le_card F ?_ hG) (add_bound_planar_tensor_families F (triImpl Y J ⊞ Z) α β 1 ?_ hG)
  · refine .ite_mul_ite_ne_right_iff id id ?_ fun _ => le_rfl
    rintro ((a | a) | a) ((b | b) | b) <;> funext k x <;> simp [α, β]
  · rintro ((a | a) | a) ((b | b) | b) k x hx <;> first | exact absurd rfl hx | simp [α, β]

theorem valuation_bound_ite_ne_right_iff_reducible (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.intermediateFieldGt J).symDistinct K) (Y.symDistinct K ⊞ Y.intermediateFieldGt J) :=
  (sym_distinct_tri Y J hG).mul_one_in_proof_is_left_sum_bool (tri_sym_distinct Y J) zero_le_one hG

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.SubringIsomorphic
