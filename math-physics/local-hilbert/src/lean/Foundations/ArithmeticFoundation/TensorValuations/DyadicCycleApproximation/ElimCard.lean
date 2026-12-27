-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.TensorValuations.DyadicCycleApproximation.SubLoc
public import ArithmeticFoundation.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem prod_identity_elim_card (c : LamDenseIsDenseLamData g → ℚ) (B : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentitySumProductFormulas (fun s => c s • B s) = (∏ s, c s) • algebraMapIdentitySumProductFormulas B := by
  funext x
  simp [algebraMapIdentitySumProductFormulas, prod_mul_distrib, mul_sum]

theorem sum_identity_elim_card {ι : LamDenseIsDenseLamData g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (WeierstrassCurveSubmodule → Q) → ℚ) (x : MvPolynomialMatrix g → Q) :
    algebraMapIdentitySumProductFormulas (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, algebraMapIdentitySumProductFormulas (fun s => B s (i s)) x := by
  simp only [algebraMapIdentitySumProductFormulas, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def lastElimCard (a : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q → ℤ) (x : MvPolynomialMatrix g → Q) (j : MeasureProdCondition g) : ℤ :=
  ∑ t : Q, if ∀ p, lastInProof p = j → t = x p then ∏ s, ∏ l, if succCastSucc s l = j then a s l t else 1 else 0

theorem prod_identity_dyadic_cycle_approximation (a : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q → ℤ) (x : MvPolynomialMatrix g → Q) :
    algebraMapIdentitySumProductFormulas (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (lastElimCard a x j : ℚ) := by
  simp only [← Int.cast_prod, lastElimCard, prod_univ_sum, Fintype.piFinset_univ, algebraMapIdentitySumProductFormulas, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (MeasureProdCondition g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (MeasureProdCondition g)))]
  simp

theorem sum_congr_if_congr_eq {a a' : LamDenseIsDenseLamData g → WeierstrassCurveSubmodule → Q → ℤ} {x x' : MvPolynomialMatrix g → Q} {j : MeasureProdCondition g}
    (ha : ∀ s l, succCastSucc s l = j → a s l = a' s l) (hx : ∀ p, lastInProof p = j → x p = x' p) :
    lastElimCard a x j = lastElimCard a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def elimCardDyadicCycleApproximation {E : Type} (sz : LamDenseIsDenseLamData g → E → ℕ) :
    (∀ w : LamDenseIsDenseLamData g × E ⊕ MvPolynomialMatrix g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (MvPolynomialMatrix g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem push_log_identity_elim_card {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → WeierstrassCurveSubmodule) (R : LamDenseIsDenseLamData g → (WeierstrassCurveSubmodule → Q) → ℚ) (sz : LamDenseIsDenseLamData g → E → ℕ) (heightLeFinrank : ∀ s i, 0 < sz s i)
    (hR : ∀ s, MaxCondition (R s) (logIdentity en fun i => Fin (sz s i))) (π : MeasureProdCondition g → Λ) (hm : MvPolynomialMatrix g → Λ) :
    MaxCondition (push hm (algebraMapIdentitySumProductFormulas R))
      (logIdentity (E := LamDenseIsDenseLamData g × E ⊕ MvPolynomialMatrix g)
        (Sum.elim (fun w b => π (succCastSucc w.1 (en w.2 b))) fun e b => cond b (hm e) (π (lastInProof e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).x_mem_c
  have : ∀ w : LamDenseIsDenseLamData g × E ⊕ MvPolynomialMatrix g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, heightLeFinrank _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine MaxCondition.log_identity_sub_loc (F := MeasureProdCondition g ⊕ MvPolynomialMatrix g) (Sum.elim π hm)
    (fun f x y => f.elim (lastElimCard (fun s l t => a s l t ((elimCardDyadicCycleApproximation (Q := Q) sz y).1 s)) (elimCardDyadicCycleApproximation sz y).2)
      fun p => if (elimCardDyadicCycleApproximation sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine sum_congr_if_congr_eq (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (elimCardDyadicCycleApproximation (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      sum_identity_elim_card]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← prod_identity_dyadic_cycle_approximation]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end GridTensorNetworks

end ArithmeticProofFramework
