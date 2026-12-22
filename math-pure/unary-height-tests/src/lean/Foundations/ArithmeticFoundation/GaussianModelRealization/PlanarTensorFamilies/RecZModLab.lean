-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.Triv

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.SubringIsomorphic
open Flat (vleft)
variable {H : PostCarrierPostNode} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def add_bound_transfer (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem add_bound_pos_rec_z_mod_lab (R G : ℝ) : 0 < add_bound_transfer R G := Real.exp_pos _

theorem exp_le_add_bound {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((vleft (Sum.elim (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) q) - vleft fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) *
      Real.log (Fintype.card Bool) / G) ≤ add_bound_transfer R G := by
  have h1 : vleft (Sum.elim (fun v : aevalMembership H.L => H.surjectiveIffValuation h s v) q) ≤ h + Real.pi * R := by
    refine vleft_le_add _ hh hR ?_
    rintro (⟨v, hvImpl⟩ | p)
    · simp only [aevalMembership, mem_insert, mem_singleton] at hvImpl
      rcases hvImpl with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.h_le_vleft hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [add_bound_transfer, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def recZModLab (P : SubringIsomorphic H K') (Z : SubringIsomorphic H K) (h s : ℝ) : KroneckerMapTraceEnd :=
  ((cutOutInWeightGt H K ⊞ Z).recZMod h s).recPlanarTensorFamilies .o fun x => (cardEqAlgebraMap P h (lab (cutOutInWeightGt H K) Z h s .o x)).zModMaskRightNeZeroOfMul F

theorem node_ne_zero_rec_z_mod_lab {P : SubringIsomorphic H K'} (hP : (P.recZMod h h).T ≠ 0) : ∀ m, (cardEqAlgebraMap P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [triv_ne_zero, hP]

theorem sym_distinct_le_add_bound {P : SubringIsomorphic H K'} (hP : (P.recZMod h h).T ≠ 0) (Z : SubringIsomorphic H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.symDistinct K ⊞ Z).ex F h s G ≤ (recZModLab F P Z h s).ex F G * add_bound_transfer R G := by
  have h1 := ((KroneckerMapTraceEnd.eval_distinct_exp_mul_refl_trans_gen ((P.symDistinct K ⊞ Z).recZMod h s) .o (lab (P.symDistinct K) Z h s .o) H.d).trans
    (z_x_condition_comap_identity P Z h s).1).sum_le_card F hG
  have h2 := KroneckerMapTraceEnd.z_mod_bound_kronecker_map_trace_end F ((cutOutInWeightGt H K ⊞ Z).recZMod h s) (aevalMembership H.L) (lab (cutOutInWeightGt H K) Z h s) (rec_z_mod_aeval_membership _ _ h s) aeval_membership_membership
    (cardEqAlgebraMap P h) (node_ne_zero_rec_z_mod_lab hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (exp_le_add_bound _ hG hh hR ?_) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem sym_distinct_bound {P : SubringIsomorphic H K'} (hP : (P.recZMod h h).T ≠ 0) (Z : SubringIsomorphic H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (recZModLab F P Z h s).ex F G ≤ (P.symDistinct K ⊞ Z).ex F h s G * add_bound_transfer R G := by
  have h1 := KroneckerMapTraceEnd.z_mod_bound_exp_mul_refl_trans_gen F ((cutOutInWeightGt H K ⊞ Z).recZMod h s) .o (lab (cutOutInWeightGt H K) Z h s .o) (cardEqAlgebraMap P h) (node_ne_zero_rec_z_mod_lab hP) hG
  have h2 := KroneckerMapTraceEnd.exp_bound_decidable_eq F ((P.symDistinct K ⊞ Z).recZMod h s) (aevalMembership H.L) (lab (P.symDistinct K) Z h s) (rec_z_mod_aeval_membership _ _ h s) aeval_membership_membership H.d hG
  exact h1.trans (((z_x_condition_comap_identity P Z h s).2.sum_le_card F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (exp_le_add_bound _ hG hh hR fun l => .inl (hd l)) (KroneckerMapTraceEnd.value_nonneg_exp_mul_refl_trans_gen F _ _))))

theorem z_x_condition_rec_z_mod_lab {P : SubringIsomorphic H K'} {P' : SubringIsomorphic H K''} (hvImpl : (P.recZMod h h).zModMaskRightNeZeroOfMul F ≤ (P'.recZMod h h).zModMaskRightNeZeroOfMul F) (Z : SubringIsomorphic H K) :
    (recZModLab F P Z h s).ZXCondition (recZModLab F P' Z h s) := by
  refine key_prod_ite_zero id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => add_identity_triv ((cutOutInWeightGt H K ⊞ Z).recZMod h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
  rcases a with a | a
  exacts [hvImpl, le_rfl]

theorem add_bound_sym_distinct {P : SubringIsomorphic H K'} {P' : SubringIsomorphic H K''} (hP : (P.recZMod h h).T ≠ 0) (hvImpl : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (add_bound_transfer R G ^ 2) (P.symDistinct K) (P'.symDistinct K) := by
  intro Z
  have hP' : (P'.recZMod h h).T ≠ 0 := fun h0 => (KroneckerMapTraceEnd.value_pos_exp_mul_refl_trans_gen F h hP).not_ge (hvImpl.trans_eq (ite_eq_left h0))
  have hv' : (P.recZMod h h).zModMaskRightNeZeroOfMul F ≤ (P'.recZMod h h).zModMaskRightNeZeroOfMul F := by
    rwa [ex, ex, KroneckerMapTraceEnd.ex, KroneckerMapTraceEnd.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at hvImpl
  have h1 := sym_distinct_le_add_bound F (s := s) hP Z hG hh.le hR hd
  have h2 := ((z_x_condition_rec_z_mod_lab F (s := s) hv' Z).sum_le_card F hG).trans (sym_distinct_bound F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (add_bound_pos_rec_z_mod_lab R G).le).trans_eq ?_)
  ring

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.SubringIsomorphic
