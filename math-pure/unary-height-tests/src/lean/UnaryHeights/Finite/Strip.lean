module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.RangeGtRel
public import ArithmeticFoundation.ArakelovDegreeBounds.FiltrationHeights.KroneckerMatrices

@[expose] public section

/-! A uniform sandwich makes two ostensibly infinitary operations exact. -/

noncomputable section
namespace HeightTest
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem

variable {T : ClosedSubmoduleSystem} {i k : Type} [Fintype i] [Fintype k]

/-- A strip of radius b about the unit in the real shift scale. -/
def Strip (T : ClosedSubmoduleSystem) (b : ℝ) (X : T.Sub i) : Prop :=
  T.scale b (T.o.pow i) ≤ X ∧ X ≤ T.scale (-b) (T.o.pow i)

theorem integral_image (T : ClosedSubmoduleSystem) (t : Matrix k i ℤ) (q : ℝ) :
    (T.scale q (T.o.pow i)).map t ≤ T.scale q (T.o.pow k) := by
  rw [← map_matrix_eq_units q _ h_ss_identity_mem]
  exact (monotone_in_proof q (T.map_mem_C t _ h_ss_identity_mem) h_ss_identity_mem).mpr
    (Sub.arithmetic_action_sum_mem_le t _)

namespace Strip

variable {X : T.Sub i} {Y : T.Sub k} {a b : ℝ}

theorem unit (T : ClosedSubmoduleSystem) (i : Type) [Fintype i] :
    Strip T 0 (T.o.pow i) := by
  simp only [Strip, neg_zero, s_identity h_ss_identity_mem, le_refl, and_self]

theorem seed (h : T.IsPure X) (n : ℕ) : Strip T n (T.subInProof n X) := by
  refine ⟨le_sup_right, sup_le (h.2.1.trans ?_) ?_⟩
  · have l := sub_add_cancel_sub_nonneg_le (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) n))
      (h_ss_identity_mem (T := T) (ι := i))
    rwa [s_identity h_ss_identity_mem] at l
  · exact sub_add_cancel_sub_nonneg_le (neg_le_self (by positivity)) h_ss_identity_mem

theorem widen (h : Strip T a X) (l : a ≤ b) : Strip T b X :=
  ⟨(sub_add_cancel_sub_nonneg_le l h_ss_identity_mem).trans h.1,
    h.2.trans (sub_add_cancel_sub_nonneg_le (neg_le_neg l) h_ss_identity_mem)⟩

theorem move (h : Strip T a X) (m : X ∈ T.C i) (q : ℝ) :
    Strip T (a + |q|) (T.scale q X) := by
  have z := T.scale_mem_C a _ (h_ss_identity_mem (T := T) (ι := i))
  have z' := T.scale_mem_C (-a) _ (h_ss_identity_mem (T := T) (ι := i))
  have l := (monotone_in_proof q z m).mpr h.1
  have r := (monotone_in_proof q m z').mpr h.2
  rw [← single_eq_mul _ _ h_ss_identity_mem] at l r
  exact ⟨(sub_add_cancel_sub_nonneg_le (by linarith [le_abs_self q]) h_ss_identity_mem).trans l,
    r.trans (sub_add_cancel_sub_nonneg_le (by linarith [neg_le_abs q]) h_ss_identity_mem)⟩

theorem add (h : Strip T a X) (g : Strip T b Y) (t : Matrix k i ℤ) :
    Strip T (max a b) (X.map t ⊔ Y) := by
  have u := h.widen (le_max_left a b)
  have v := g.widen (le_max_right a b)
  exact ⟨v.1.trans le_sup_right,
    sup_le ((mono_identity t u.2).trans (integral_image T t _)) v.2⟩

theorem cut (h : Strip T a X) (g : Strip T b Y) (t : Matrix k i ℤ) :
    Strip T (max a b) (X ⊓ Y.comap t) := by
  have u := h.widen (le_max_left a b)
  have v := g.widen (le_max_right a b)
  exact ⟨le_inf u.1 (comap_submodule_iff.mp ((integral_image T t _).trans v.1)),
    inf_le_left.trans u.2⟩

/-- The right inverse makes the extra summand redundant at the computed depth. -/
theorem project [DecidableEq k] (h : Strip T a X) (f : Matrix k i ℤ) (s : Matrix i k ℤ)
    (e : f * s = 1) : X.map f ⊔ T.scale a (T.o.pow k) = X.map f := by
  have u := mono_identity f ((integral_image T s a).trans h.1)
  rw [h_identity, e, matrix_eq_s] at u
  exact sup_eq_left.mpr u

/-- The left inverse makes the bounding intersection redundant. -/
theorem pull [DecidableEq k] (h : Strip T a X) (j : Matrix i k ℤ) (r : Matrix k i ℤ)
    (e : r * j = 1) : T.scale (-a) (T.o.pow k) ⊓ X.comap j = X.comap j := by
  have u := (comap_submodule_iff.mp ((mono_identity r h.2).trans (integral_image T r _)))
  have v := monotone_setoid j u
  rw [comap_eq_v, e, comap_one] at v
  exact inf_eq_right.mpr v

end Strip

end HeightTest
