-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesEqProd

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open MvPolynomialMatrix
variable {A B ι : Type} [Fintype ι] {c : ι → MvPolynomialMatrix A} {e : MvPolynomialMatrix (ι × A)}

theorem loc_in_proof_product_submodules_comap_submodule_planar_tensor_families (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentitySubmonoid (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.supportLeUniv (n i y) ≤ (c i).supportLeUniv y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (fromBlocksIdentity : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, fromBlocksIdentity l i = fromBlocksIdentity l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = fromBlocksIdentity l i) :
    e.Loc (detEqFromCols c) := by
  refine Loc.loc_in_proof_sup_identity n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = fromBlocksIdentity l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (fromBlocksIdentity l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (sup_identity_identity_trans y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => sup_identity_eq_none y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v hvImpl
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((sup_identity_identity_trans y l).symm.trans hvImpl)
        exact hr j y l
      · cases (sup_identity_eq_none y hj l).symm.trans hvImpl
    · intro h
      exact hn i y l fun l' hl => by cases (sup_identity_identity_trans y l').symm.trans (h ⟨i, l'⟩ hl)

theorem loc_in_proof_product_submodules_comap_submodule (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentitySubmonoid (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).supportLeUniv y ≤ e.supportLeUniv (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (detEqFromCols c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (detEqFromCols c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = supIdentity c i y) : (detEqFromCols c).Loc e := by
  refine Loc.loc_in_proof_mv_polynomial_matrix (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (aeval_identity_mem_submonoid (detEqFromCols c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, sup_identity_identity_mv_polynomial_matrix]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (aeval_identity_iff_p.1 h).trans (hn _ _)
    exact (sup_identity_identity_det_eq_from_cols y).trans_le (hw _ y)

theorem loc_lab (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentitySubmonoid (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).supportLeUniv y ≤ e.supportLeUniv (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (detEqFromCols c).Loc (e.lab id Prod.fst e.d) := by
  classical
  refine loc_in_proof_product_submodules_comap_submodule (e := e.lab id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (lab_eq_inl e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (iff_sup_identity _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aeval_identity_identity_planar_tensor_families _ _).symm.trans (congrArg aevalIdentitySubmonoid (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem lab_gt_loc_product_submodules_comap_submodule (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.lab id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.loc_in_proof_mv_polynomial_matrix_loc (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => aevalIdentitySubmonoid (x (.inr ()) = idx fun l => x (.inl l)))
    (ProdCoeSortCondition.z_mod_iff (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (lab_eq_inl e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (aevalIdentitySubmonoid · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → MvPolynomialMatrix A) (a' : ι' → MvPolynomialMatrix B)

def comapSubmodulePlanarTensorFamilies : MvPolynomialMatrix ((ι × ι') × A × B) :=
  ((detEqFromCols a).mul (detEqFromCols a')).comapSubmodule fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def recRestrict (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (comapSubmodulePlanarTensorFamilies a a').X l :=
  Sum.rec (supIdentity a p.1 fun l => y (.inl l)) (supIdentity a' p.2 fun l => y (.inr l))

private def comapSubmoduleProductSubmodulesComapSubmodule : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (comapSubmodulePlanarTensorFamilies a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem comap_submodule_eq_aeval_identity (ω x) : (comapSubmodulePlanarTensorFamilies a a').T ω x =
    ∑ y, aevalIdentitySubmonoid (x = recRestrict a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (sup_identity_identity_mv_polynomial_matrix ..) (sup_identity_identity_mv_polynomial_matrix ..)).trans
    ((inl_eq_sum (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((aeval_identity_identity_planar_tensor_families ..).symm.trans (congrArg aevalIdentitySubmonoid (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem comap_submodule_identity_support_le_univ (p y) : (comapSubmodulePlanarTensorFamilies a a').supportLeUniv (recRestrict a a' p y) = ((a p.1).mul (a' p.2)).supportLeUniv y :=
  (inl_identity_mv_polynomial_matrix_loc (detEqFromCols a) (detEqFromCols a') _).trans ((congrArg₂ (· + ·) (sup_identity_identity_det_eq_from_cols _) (sup_identity_identity_det_eq_from_cols _)).trans (inl_identity_mv_polynomial_matrix_loc ..).symm)

private theorem comap_submodule_identity_product_submodules_comap_submodule (q) : (comapSubmodulePlanarTensorFamilies a a').d (comapSubmoduleProductSubmodulesComapSubmodule a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem comap_submodule_gt_product_submodules_comap_submodule : (comapSubmodulePlanarTensorFamilies a a').Loc (detEqFromCols fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine loc_in_proof_product_submodules_comap_submodule_planar_tensor_families (recRestrict a a') (comap_submodule_eq_aeval_identity a a') (fun p y => (comap_submodule_identity_support_le_univ a a' p y).le) (comapSubmoduleProductSubmodulesComapSubmodule a a')
    (comap_submodule_identity_product_submodules_comap_submodule a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [sup_identity_identity_trans _ l, sup_identity_identity_trans _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact sup_identity_eq_none _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact sup_identity_eq_none _ (by rintro rfl; exact h (.inr l) rfl) l

theorem loc_gt_product_submodules_comap_submodule : (detEqFromCols fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((comapSubmodulePlanarTensorFamilies a a').lab id Prod.fst (comapSubmodulePlanarTensorFamilies a a').d) := by
  refine loc_lab (recRestrict a a') (comap_submodule_eq_aeval_identity a a') (fun p y => (comap_submodule_identity_support_le_univ a a' p y).ge) (comapSubmoduleProductSubmodulesComapSubmodule a a')
    (comap_submodule_identity_product_submodules_comap_submodule a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [sup_identity_identity_trans _ l, sup_identity_identity_trans _ l]

theorem comap_submodule_gt_loc : ((comapSubmodulePlanarTensorFamilies a a').lab id Prod.fst fun _ : Unit => 0).Loc (comapSubmodulePlanarTensorFamilies a a') :=
  lab_gt_loc_product_submodules_comap_submodule (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (value_eq_zero_sup_identity hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (value_eq_zero_sup_identity hx))
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → MvPolynomialMatrix A)

def productSubmodulesComapSubmodule (P : Type) [Fintype P] : MvPolynomialMatrix ((P → ι) × (P → A)) :=
  (MvPolynomialMatrix.productSubmodules fun _ : P => detEqFromCols a).comapSubmodule fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def supIdentityProductSubmodulesComapSubmodule (f : P → ι) (y : ∀ l, (MvPolynomialMatrix.productSubmodules fun p => a (f p)).X l) : ∀ l, (productSubmodulesComapSubmodule a P).X l :=
  fun l => supIdentity a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem aeval_identity_identity_product_submodules_comap_submodule (ω : (P → ι) × (P → A)) (x) : (productSubmodulesComapSubmodule a P).T ω x =
    ∑ y, aevalIdentitySubmonoid (x = supIdentityProductSubmodulesComapSubmodule a ω.1 y) * (MvPolynomialMatrix.productSubmodules fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => sup_identity_identity_mv_polynomial_matrix a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((aeval_identity_identity_submonoid _).symm.trans (congrArg aevalIdentitySubmonoid ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem sup_identity_eq_product_submodules (f : P → ι) (y) : (productSubmodulesComapSubmodule a P).supportLeUniv (supIdentityProductSubmodulesComapSubmodule a f y) = (MvPolynomialMatrix.productSubmodules fun p => a (f p)).supportLeUniv y :=
  (product_submodules_eq_sum (fun _ : P => detEqFromCols a) (supIdentityProductSubmodulesComapSubmodule a f y)).trans
    ((sum_congr rfl fun p _ => sup_identity_identity_det_eq_from_cols fun l' => y ⟨p, l'⟩).trans (product_submodules_eq_sum (fun p => a (f p)) y).symm)

theorem product_submodules_gt_product_submodules_comap_submodule : (productSubmodulesComapSubmodule a P).Loc (detEqFromCols fun f : P → ι => MvPolynomialMatrix.productSubmodules fun p => a (f p)) := by
  refine loc_in_proof_product_submodules_comap_submodule_planar_tensor_families (supIdentityProductSubmodulesComapSubmodule a) (aeval_identity_identity_product_submodules_comap_submodule a) (fun f y => (sup_identity_eq_product_submodules a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => sup_identity_identity_trans _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact sup_identity_eq_none _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
