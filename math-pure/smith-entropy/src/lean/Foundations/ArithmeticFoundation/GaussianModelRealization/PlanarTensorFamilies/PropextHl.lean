-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialMatrixShift

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.MvPolynomialMatrix
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def IndexMatrixCondition (e : MvPolynomialMatrix A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, aevalIdentitySubmonoid (x = n ω p) * c ω p

theorem IndexMatrixCondition.self (e : MvPolynomialMatrix A) : e.IndexMatrixCondition (fun _ y => y) e.T := fun ω x => (aeval_identity_identity_congr_arg x (e.T ω)).symm

def algebraicIndependentAlgebraic (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem add_identity_propext_hl (e : MvPolynomialMatrix A) (f : MvPolynomialMatrix B) (x y) : (e.mul f).supportLeUniv (algebraicIndependentAlgebraic e f x y) = e.supportLeUniv x + f.supportLeUniv y := inl_identity_mv_polynomial_matrix_loc ..

theorem IndexMatrixCondition.mul {e : MvPolynomialMatrix A} {f : MvPolynomialMatrix B} {n c n' c'} (h : e.IndexMatrixCondition (P := P) n c) (h' : f.IndexMatrixCondition (P := P') n' c') :
    (e.mul f).IndexMatrixCondition (P := fun ω => P ω.1 × P' ω.2) (fun ω p => algebraicIndependentAlgebraic e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (aeval_identity_identity_planar_tensor_families _ _).symm.trans (congrArg aevalIdentitySubmonoid (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem IndexMatrixCondition.det_eq_from_cols [Fintype ι] {a : ι → MvPolynomialMatrix A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).IndexMatrixCondition (P := P i) (n i) (c i)) :
    (detEqFromCols a).IndexMatrixCondition (P := fun ω => P ω.1 ω.2) (fun ω p => supIdentity a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [sup_identity_identity_mv_polynomial_matrix, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (aevalIdentitySubmonoid (x = supIdentity a ω.1 _)), aeval_identity_identity_symm]

theorem IndexMatrixCondition.det_log {e e' : MvPolynomialMatrix A} {m n c} (h : e.IndexMatrixCondition (P := P) m c) (h' : e'.IndexMatrixCondition n c)
    (hdetImpl : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.supportLeUniv (m ω p) ≤ e'.supportLeUniv (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (hdetImpl l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.loc_in_proof_mv_polynomial_matrix n c h' (aeval_identity_mem_submonoid e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (aeval_identity_iff_p.1 hx)
    exact hw ω p

end ArithmeticProofFramework.FlatRealization.MvPolynomialMatrix
