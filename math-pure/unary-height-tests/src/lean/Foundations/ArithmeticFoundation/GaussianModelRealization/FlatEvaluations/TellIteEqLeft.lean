-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.Restrict
public import ArithmeticFoundation.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory

variable {A B ι κ : Type}

def HaveIPropDecidableConditionTellIteEqLeft (e : MvPolynomialMatrix A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem not_not_in_proof {e : MvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) = 1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    HaveIPropDecidableConditionTellIteEqLeft e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun hNeInProof => h (h0 ω z hNeInProof)

theorem HaveIPropDecidableConditionTellIteEqLeft.ack_membership {e : MvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} (h : HaveIPropDecidableConditionTellIteEqLeft e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem HaveIPropDecidableConditionTellIteEqLeft.eq {e : MvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} (h : HaveIPropDecidableConditionTellIteEqLeft e ψ) {ω : A} {z} (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun hNeInProof => hz ((h ω z).trans (ite_eq_right hNeInProof))

section tell
variable {e : MvPolynomialMatrix A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (lab : ∀ p, A → M p) (q : Q → EuclideanPlane)

def labTellIteEqLeft (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.labGtRec M lab q).X l := Sum.rec (ψ ω) fun p => lab p ω

theorem HaveIPropDecidableConditionTellIteEqLeft.lab_gt_rec (h : HaveIPropDecidableConditionTellIteEqLeft e ψ) : HaveIPropDecidableConditionTellIteEqLeft (e.labGtRec M lab q) (labTellIteEqLeft M lab q ψ) := by
  refine not_not_in_proof (fun ω => (ite_eq_left fun _ => rfl).trans (h.ack_membership ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = lab p ω := not_not.1 fun hNeInProof => hz (ite_eq_right hNeInProof)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem lab_eq_inl_self_sum_of_is_empty (ω : A) : (e.labGtRec M lab q).supportLeUniv (labTellIteEqLeft M lab q ψ ω) = e.supportLeUniv (ψ ω) :=
  congrArg (· + e.finsuppStrictBound) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section detEqFromCols
variable [Fintype ι] {a : ι → MvPolynomialMatrix A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def recFlatEvaluations (a : ι → MvPolynomialMatrix A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (MvPolynomialMatrix.detEqFromCols a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem rec_identity_flat_evaluations (i : ι) (ω : A) (l : (a i).L) : recFlatEvaluations a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem rec_eq_none {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : recFlatEvaluations a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem rec_in_proof_tell_ite_eq_left (h : ∀ i, HaveIPropDecidableConditionTellIteEqLeft (a i) (ψ i)) : HaveIPropDecidableConditionTellIteEqLeft (MvPolynomialMatrix.detEqFromCols a) (recFlatEvaluations a ψ) := by
  classical
  refine not_not_in_proof (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => rec_eq_none hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ hNeInProof => ?_) (by simp)).trans
      ((ite_eq_left fun l => rec_identity_flat_evaluations i ω l).trans ((h i).ack_membership ω))
    exact ite_eq_right fun hx => hNeInProof (funext fun l => Option.some.inj ((hx l).symm.trans (rec_identity_flat_evaluations i ω l)))
  · have h1 : z none = i := not_not.1 fun hNeInProof => hz (ite_eq_right hNeInProof)
    have hz1Impl := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun hNeInProof => hz1Impl (ite_eq_right hNeInProof)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => hz1Impl ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun hNeInProof => hx (ite_eq_right hNeInProof)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (rec_identity_flat_evaluations j ω l).symm
      · exact (h2 j l hj).trans (rec_eq_none hj ω l).symm

theorem rec_identity_tell_ite_eq_left (i : ι) (ω : A) : (MvPolynomialMatrix.detEqFromCols a).supportLeUniv (recFlatEvaluations a ψ (i, ω)) = (a i).supportLeUniv (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).finsuppStrictBound) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (rec_identity_flat_evaluations i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (rec_eq_none hj ω l)

theorem i_identity_tell_ite_eq_left {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : recFlatEvaluations a ψ (i, ω) (some ⟨i, l⟩) = recFlatEvaluations a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun hNeInProof => by
    cases ((rec_identity_flat_evaluations i ω l).symm.trans h).trans (rec_eq_none hNeInProof ω' l)
  exact ⟨rfl, Option.some.inj (((rec_identity_flat_evaluations i ω l).symm.trans h).trans (rec_identity_flat_evaluations i ω' l))⟩

theorem rec_identity {a' : ι → MvPolynomialMatrix A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : recFlatEvaluations a' ψ' s (some ⟨j, l'⟩) = recFlatEvaluations a' ψ' s' (some ⟨j, l'⟩)) :
    recFlatEvaluations a ψ s (some ⟨j, l⟩) = recFlatEvaluations a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := i_identity_tell_ite_eq_left h
    exact (rec_identity_flat_evaluations j ω l).trans ((congrArg some (hl _ _ h2)).trans (rec_identity_flat_evaluations j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (i_identity_tell_ite_eq_left h.symm).1
    exact (rec_eq_none hi ω l).trans (rec_eq_none hi' ω' l).symm
end detEqFromCols

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : MvPolynomialMatrix B} {u : MvPolynomialMatrix A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def recTellIteEqLeft (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (integral_identity_identity_evaluation_of_tags s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem rec_gt_flat_evaluations (k : B → A → ℚ) (ht : HaveIPropDecidableConditionTellIteEqLeft t χ) (hu : HaveIPropDecidableConditionTellIteEqLeft u ψ) :
    HaveIPropDecidableCondition (integral_identity_identity_evaluation_of_tags s t u k) (fun σ => k σ.1 σ.2) (recTellIteEqLeft s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.ack_membership β) (hu.ack_membership α)).trans (by ring)
  · by_contra hNeInProof
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNeInProof
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem inl_identity_mv_polynomial_matrix_shift (k : B → A → ℚ) (σ : B × A) :
    (integral_identity_identity_evaluation_of_tags s t u k).supportLeUniv (recTellIteEqLeft s k χ ψ σ) = t.supportLeUniv (χ σ.1) + u.supportLeUniv (ψ σ.2) :=
  (congrArg (· + (t.finsuppStrictBound + u.finsuppStrictBound)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : MvPolynomialMatrix A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def recEvalEqZero (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (evalEqZero s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem rec_gt_tell_ite_eq_left (ht : HaveIPropDecidableConditionTellIteEqLeft t χ) (hu : HaveIPropDecidableConditionTellIteEqLeft u ψ) : HaveIPropDecidableCondition (evalEqZero s t u) (fun _ => 1) (recEvalEqZero s χ ψ) := by
  classical
  have h := (rec_gt_flat_evaluations s (fun β α => if β = α then 1 else 0) ht hu).restrict_impl (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem rec_eq_log (ω : A) :
    (evalEqZero s t u).supportLeUniv (recEvalEqZero s χ ψ ω) = t.supportLeUniv (χ ω) + u.supportLeUniv (ψ ω) - s * Real.log (Fintype.card A) :=
  (add_identity_flat_evaluations _ _ _).trans (congrArg (· + _) (inl_identity_mv_polynomial_matrix_shift s _ (ω, ω)))
end pair

section adjoinIdentity
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → MvPolynomialMatrix A} {a : ι → MvPolynomialMatrix A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def adjoinIdentityTellIteEqLeft (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (adjoinIdentity s b a m).X v := Sum.rec (recFlatEvaluations b χ (σ.1.1, σ.2)) (recFlatEvaluations a ψ (σ.1.2, σ.2))

theorem adjoin_identity_gt (hb : ∀ k, HaveIPropDecidableConditionTellIteEqLeft (b k) (χ k)) (ha : ∀ i, HaveIPropDecidableConditionTellIteEqLeft (a i) (ψ i)) :
    HaveIPropDecidableCondition (adjoinIdentity s b a m) (fun σ => m σ.1.1 σ.1.2) (adjoinIdentityTellIteEqLeft s m χ ψ) := by
  classical
  have h := (rec_gt_flat_evaluations s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (rec_in_proof_tell_ite_eq_left hb) (rec_in_proof_tell_ite_eq_left ha)).restrict_impl
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem adjoin_identity_eq_inl (σ : (κ × ι) × A) : (adjoinIdentity s b a m).supportLeUniv (adjoinIdentityTellIteEqLeft s m χ ψ σ) =
    (b σ.1.1).supportLeUniv (χ _ σ.2) + (a σ.1.2).supportLeUniv (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← rec_identity_tell_ite_eq_left (ψ := χ), ← rec_identity_tell_ite_eq_left (ψ := ψ)]
  exact (add_identity_flat_evaluations _ _ _).trans (congrArg (· + _) (inl_identity_mv_polynomial_matrix_shift s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem lab_condition_gt_lab {M : Type} {lab : A → M} {p : EuclideanPlane}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → lab ω = lab ω') :
    LabCondition (adjoinIdentity s b a m) (adjoinIdentityTellIteEqLeft s m χ ψ) p fun σ => (σ.1.2, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := i_identity_tell_ite_eq_left (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (hlab _ _ h2)

theorem lab_condition_gt_lab_tell_ite_eq_left {M : Type} {lab : A → M} {p : EuclideanPlane}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → lab ω = lab ω') :
    LabCondition (adjoinIdentity s b a m) (adjoinIdentityTellIteEqLeft s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := i_identity_tell_ite_eq_left (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (hlab _ _ h2)
end adjoinIdentity

end ArithmeticProofFramework.FlatRealization.PropDecidableFlatTheory
