-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.Submodule
public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.OptSumUnivFive

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
variable {D IsSymmSubCondition X Λ W : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev IntermediateFieldFinInf (D IsSymmSubCondition : Type) := D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition

section cells
variable (cl : IntermediateFieldFinInf D IsSymmSubCondition → Bool → Fin z → Λ) (g : TwoFamGenSymData D IsSymmSubCondition)
def ofNatCond : Fin 4 → Fin z → Λ := ![cl (toAffinePointSumLeIsNonarchimedean g) false, cl (expIdentitySumLeIsNonarchimedean g) false, cl (toAffinePointSumLeIsNonarchimedean g) true, cl (expIdentitySumLeIsNonarchimedean g) true]
def ofNatCondFinInf (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ := ofNatCond cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - toAffinePoint s * 4)))
def condEqualityGadgets (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![condSide (!b) false false, condSide (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev SubalgebraMatrix (D IsSymmSubCondition Λ : Type) (z : ℕ) := Λ ⊕ (TwoFamGenSymData D IsSymmSubCondition × Fin 4) × Bool × Fin z
def ofRealIdentityFinInf (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : SubalgebraMatrix D IsSymmSubCondition Λ z :=
  let v := condEqualityGadgets b p t
  let u := cond t (.inl (ofNatCondFinInf cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (ofNatCond cl g v j), .inl (ofNatCond cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : IntermediateFieldFinInf D IsSymmSubCondition → Bool → Fin z → Λ) (n : IntermediateFieldFinInf D IsSymmSubCondition → X → ℕ)
def injectiveInjectiveFinInf (g : TwoFamGenSymData D IsSymmSubCondition) (v : Fin 4) (o : X) : X × FrameCondition D IsSymmSubCondition := (mvPolynomialIdentitySumLeIsNonarchimedean π g v o, existsCastSubmatrix g v)
lemma injective_injective_injective (g : TwoFamGenSymData D IsSymmSubCondition) (v) : (injectiveInjectiveFinInf π g v).Injective := fun _ _ h => (mvPolynomialIdentitySumLeIsNonarchimedean π g v).injective (congrArg Prod.fst h)
def injectiveInjective (o : X) (g : TwoFamGenSymData D IsSymmSubCondition) : ℕ × ℕ := (n (toAffinePointSumLeIsNonarchimedean g) o, n (expIdentitySumLeIsNonarchimedean g) o)
def SumMemSubmoduleFinInf (a : X × FrameCondition D IsSymmSubCondition → Λ → W) : Prop :=
  (∀ (k : IsLeftIsRight D IsSymmSubCondition) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (toAffinePointSumLeIsNonarchimedean g) o - toAffinePoint (injectiveInjective n o g) * 4 →
      a (injectiveInjectiveFinInf π g 0 o) (ofNatCond cl g 0 j) = a (injectiveInjectiveFinInf π g 2 o) (ofNatCond cl g 2 j)) ∧
    ∀ j : Fin z, j < n (expIdentitySumLeIsNonarchimedean g) o - toAffinePoint (injectiveInjective n o g) * 4 →
      a (injectiveInjectiveFinInf π g 1 o) (ofNatCond cl g 1 j) = a (injectiveInjectiveFinInf π g 3 o) (ofNatCond cl g 3 j)
def uniformMordellCountSharpEqRoot (a : X × FrameCondition D IsSymmSubCondition → Λ → W) (g : TwoFamGenSymData D IsSymmSubCondition) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  submoduleRow (ofNatCondFinInf cl g (injectiveInjective n o g)) j fun v => a (injectiveInjectiveFinInf π g v o)

variable {π cl n}
lemma of_nat_strict_bound {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega), fun p hp => H _ ((Nat.mod_le ..).trans_lt (by omega))⟩,
    fun H j hj => if e : j < a - m then H.1 j e else ?_⟩
  simpa [Nat.sub_add_cancel (not_lt.1 e)] using H.2 (j - (a - m)) (by omega)
lemma iff_mod_add_div_dsimp {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) :=
  ⟨fun H j hj r => H _ (by have := r.2; omega), fun H p hp => by
    simpa [Nat.mod_add_div] using H ⟨p / 4, by omega⟩ (by dsimp only; omega) ⟨p % 4, by omega⟩⟩
lemma injective_injective_bound (o : X) (g : TwoFamGenSymData D IsSymmSubCondition) : toAffinePoint (injectiveInjective n o g) * 4 ≤ n (toAffinePointSumLeIsNonarchimedean g) o ∧ toAffinePoint (injectiveInjective n o g) * 4 ≤ n (expIdentitySumLeIsNonarchimedean g) o :=
  le_min_iff.1 (mul_le_min (injectiveInjective n o g))

lemma cond_iff_injective_injective (hn : ∀ k o, n k o ≤ z) (a : X × FrameCondition D IsSymmSubCondition → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (valuation_lt_one_gaussian_real_dist_condition_mono π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (valuation_lt_one_gaussian_real_dist_condition_mono π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    SumMemSubmoduleFinInf π cl n a ∧ ∀ u : (TwoFamGenSymData D IsSymmSubCondition × X) × Fin z, u.2 < toAffinePoint (injectiveInjective n u.1.2 u.1.1) →
      uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 0 = uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 2 ∧
      uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 1 = uniformMordellCountSharpEqRoot π cl n a u.1.1 u.1.2 u.2 3 := by
  rw [elim_subtype.surjective.forall, Sum.forall, Sum.forall, SumMemSubmoduleFinInf, and_assoc]
  refine and_congr Iff.rfl ?_
  simp only [Prod.forall (α := TwoFamGenSymData D IsSymmSubCondition × X), Prod.forall (β := X), ← forall_and]
  refine forall_congr' fun g => forall_congr' fun o => ?_
  rw [forall_and, forall_and, forall_and]
  have k := injective_injective_bound (n := n) o g
  have k' : toAffinePoint (injectiveInjective n o g) ≤ z := by have := hn (toAffinePointSumLeIsNonarchimedean g) o; omega
  refine (and_congr (of_nat_strict_bound k.1 (hn ..) _) (of_nat_strict_bound k.2 (hn ..) _)).trans (and_and_and_comm.trans ?_)
  rw [iff_mod_add_div_dsimp k', iff_mod_add_div_dsimp k']
  simp only [funext_iff, imp_and, forall_and]
  rfl

abbrev SubringMvPolynomialFinInf (D IsSymmSubCondition Λ : Type) (z : ℕ) := (FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) × SubalgebraMatrix D IsSymmSubCondition Λ z
variable (cl) in
def condInl (m : IsLeftIsRight D IsSymmSubCondition → ℕ) (b b' : Bool) (k : IsLeftIsRight D IsSymmSubCondition) (p : Fin 5) : Bd z (SubringMvPolynomialFinInf D IsSymmSubCondition Λ z) :=
  (if p = 0 then m (equivPermInvolutive b b' k) else 0, (false, true), fun t j =>
    (cond t (equivPerm b' k.1.2.2, k.1.2.2) (equivPerm b k.1.2.1, k.1.2.1), .inl (cl (equivPermInvolutive b b' k) t j)))
variable (cl) in
def condFinInf (μ : TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (b : Bool) (g : TwoFamGenSymData D IsSymmSubCondition) (p : Fin 5) : Bd z (SubringMvPolynomialFinInf D IsSymmSubCondition Λ z) :=
  (valuationLtOneOptSumUnivFive b (μ (numMemSpan b p g)) p, sd b p, fun t j =>
    ((existsCastSubmatrix (numMemSpan b p g) (condEqualityGadgets b p t), equivPerm b (existsCastSubmatrix (numMemSpan b p g) (condEqualityGadgets b p t))), ofRealIdentityFinInf cl (numMemSpan b p g) b (μ (numMemSpan b p g)).1 p t j))
variable (π cl n) in
def valuationLePow (μ : X → TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (op : X → Bool) (q : IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) (p : Fin 5) (o : X) : Bd z (SubringMvPolynomialFinInf D IsSymmSubCondition Λ z) :=
  q.elim (fun k => condInl cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => condFinInf cl (μ o) (op o) g p
variable (π) in
def subalgebraMatrixInl (b : Bool) (x : X × FrameCondition D IsSymmSubCondition) : X × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition := (degreeEqValuation π (equivPerm b x.2) x.1, x.2, equivPerm b x.2)
variable (π cl n) in
def InlInjectiveInjectiveCondition (μ : X → TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive) (op : X → Bool) (a : X × FrameCondition D IsSymmSubCondition → SubalgebraMatrix D IsSymmSubCondition Λ z → W) : Prop :=
  SumMemSubmoduleFinInf π cl n (fun x l => a x (.inl l)) ∧ ∀ g o, CondSideRowCondition (!op o) (toAffinePoint (μ o g).1) ((μ o g).2 !op o) (ofNatCondFinInf cl g (μ o g).1)
    fun v l => a (injectiveInjectiveFinInf π g v o) (l.map id ((g, v), ·))

variable {μ : X → TwoFamGenSymData D IsSymmSubCondition → SubmoduleOptSumUnivFive} {op : X → Bool}
lemma iff_and_assoc_and_congr (hμ : ∀ o g, (μ o g).1 = injectiveInjective n o g) (a : X → SubringMvPolynomialFinInf D IsSymmSubCondition Λ z → W) :
    (∀ q o p (j : Fin z), j < (valuationLePow π cl n μ op q p o).1 →
      a (sumLeIsNonarchimedean π q (valuationLePow π cl n μ op q p o).2.1.1 o) ((valuationLePow π cl n μ op q p o).2.2 false j) =
        a (sumLeIsNonarchimedean π q (valuationLePow π cl n μ op q p o).2.1.2 o) ((valuationLePow π cl n μ op q p o).2.2 true j)) ↔
    InlInjectiveInjectiveCondition π cl n μ op fun x l => a (subalgebraMatrixInl π (op x.1) x).1 ((subalgebraMatrixInl π (op x.1) x).2, l) := by
  rw [InlInjectiveInjectiveCondition, SumMemSubmoduleFinInf, and_assoc]
  refine Sum.forall.trans (and_congr ?_ ?_)
  · rw [forall_comm, iff_comm, forall_comm]
    refine forall_congr' fun o => ?_
    rw [(involutive_gt (op o) fun k => op (π k o)).surjective.forall]
    refine forall_congr' fun k => ?_
    simp [Fin.forall_fin_succ, equivPermInvolutive, sumLeIsNonarchimedean, valuationLePow, condInl, subalgebraMatrixInl]
  · rw [← forall_and, forall_comm, iff_comm]
    refine (forall_congr' fun g => forall_and.symm).trans (forall_comm.trans (forall_congr' fun o => ?_))
    rw [iff_comm, forall_comm, forall_congr' fun p => (involutive_in_proof_opt_sum_univ_five (op o) p).surjective.forall, forall_comm]
    refine forall_congr' fun g => ?_
    simp only [valuationLePow, condFinInf, Sum.elim_inr, involutive_in_proof_opt_sum_univ_five _ _ g, hμ, CondSideRowCondition]
    cases h : op o <;>
      simp [h, hμ, Fin.forall_fin_succ, numMemSpan, sd, condEqualityGadgets, existsCastSubmatrix, mvPolynomialIdentitySumLeIsNonarchimedean, sumLeIsNonarchimedean, degreeEqValuation, toAffinePointSumLeIsNonarchimedean, expIdentitySumLeIsNonarchimedean, ofRealIdentityFinInf, condSide, valuationLtOneOptSumUnivFive, subalgebraMatrixInl, injectiveInjectiveFinInf, injectiveInjective] <;>
      simp [equivPerm] <;> tauto

lemma sum_identity_fin_inf {M : Type} [AddCommMonoid M] (f : IntermediateFieldFinInf D IsSymmSubCondition → M) :
    ∑ k, f k = ∑ k : IsLeftIsRight D IsSymmSubCondition, f k + (∑ g, f (toAffinePointSumLeIsNonarchimedean g) + ∑ g, f (expIdentitySumLeIsNonarchimedean g)) := by
  rw [← elim_subtype.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

lemma exp_bound_fin_inf {K : ℕ} (hμ : ∀ o g, (μ o g).1 = injectiveInjective n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * toAffinePoint (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (valuationLePow π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · have := hn (equivPermInvolutive (op o) (op (π k.1.1 o)) k) o
    simp only [valuationLePow, condInl, Sum.elim_inl]; split_ifs <;> omega
  · simp only [valuationLePow, condFinInf, Sum.elim_inr]
    generalize numMemSpan _ _ _ = g
    have a := injective_injective_bound (n := n) o g; have b := hr o g !op o; have := hn (toAffinePointSumLeIsNonarchimedean g) o; have := hn (expIdentitySumLeIsNonarchimedean g) o
    fin_cases p <;> simp [valuationLtOneOptSumUnivFive, hμ, injectiveInjective] at a b ⊢ <;> omega

lemma bounded_degree_membership_fin_inf (hμ : ∀ o g, (μ o g).1 = injectiveInjective n o g) (hr : ∀ o g row, (μ o g).2 row ≤ 8 * toAffinePoint (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (valuationLePow π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [Fintype.sum_sum_type, sum_identity_fin_inf, mul_add]
  refine add_le_add ?_ ?_
  · rw [← (involutive_gt (op o) fun k => op (π k o)).bijective.sum_comp fun k : IsLeftIsRight D IsSymmSubCondition => n k o]
    simp [valuationLePow, condInl]; omega
  · simp only [valuationLePow, condFinInf, Sum.elim_inr]
    rw [sum_comm, sum_congr rfl fun p _ => (involutive_in_proof_opt_sum_univ_five (op o) p).bijective.sum_comp fun g =>
      valuationLtOneOptSumUnivFive (op o) (μ o g) p, sum_comm, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have a := injective_injective_bound (n := n) o g; have b := hr o g !op o
    simp [valuationLtOneOptSumUnivFive, hμ, injectiveInjective, Fin.sum_univ_five] at a b ⊢; omega

abbrev finInf (q : IsLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma fin_inf_eq_dim (o : X) : ∑ q, (∑ p, ((valuationLePow π cl n μ op q p o).valuationGrindPerm : ℝ)) ^ 2 / finInf q =
    (∑ k : IsLeftIsRight D IsSymmSubCondition, (n k o : ℝ) ^ 2) / 640 + dimInProof (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · conv_rhs => rw [← (involutive_gt (op o) fun k => op (π k o)).bijective.sum_comp, sum_div]
    simp [Bd.valuationGrindPerm, valuationLePow, condInl]
  · rw [dimInProof, sum_div]; rfl

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
