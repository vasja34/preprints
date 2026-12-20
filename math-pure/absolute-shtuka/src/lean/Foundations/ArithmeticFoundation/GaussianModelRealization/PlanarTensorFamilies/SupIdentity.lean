-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialMatrixLoc

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.MvPolynomialMatrix
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def supIdentity (a : ι → MvPolynomialMatrix A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (detEqFromCols a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → MvPolynomialMatrix A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem sup_identity_identity_trans (l) : supIdentity a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem sup_identity_eq_none (h : j ≠ i) (l) : supIdentity a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem iff_sup_identity {z : ∀ o, (detEqFromCols a).X o} : z = supIdentity a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => sup_identity_eq_none y h l, sup_identity_identity_trans y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (sup_identity_identity_trans y l).symm
      · exact (h₁ j l h).trans (sup_identity_eq_none y h l).symm

theorem injective_sup_identity : Function.Injective (supIdentity a i) := fun y y' h => funext fun l =>
  Option.some.inj ((sup_identity_identity_trans y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (sup_identity_identity_trans y' l)))

theorem sup_identity_identity_det_eq_from_cols : (detEqFromCols a).supportLeUniv (supIdentity a i y) = (a i).supportLeUniv y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (detEqFromCols a).wt (some p) (supIdentity a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [sup_identity_eq_none y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [sup_identity_identity_trans y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (detEqFromCols a).wt o (supIdentity a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem sup_identity_identity_mv_polynomial_matrix (a : ι → MvPolynomialMatrix A) (ω : ι × A) (z) :
    (detEqFromCols a).T ω z = ∑ y, aevalIdentitySubmonoid (z = supIdentity a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (aeval_identity_identity_trans _).trans ((congrArg _ ((aeval_identity_identity_trans _).trans
    (congrArg _ (sum_congr rfl fun _ _ => aeval_identity_identity_trans _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [iff_sup_identity, aeval_identity_identity_planar_tensor_families, mul_assoc]
  rfl

theorem sup_identity_identity_sup_identity (a : ι → MvPolynomialMatrix A) (i : ι) (ω : A) (y) : (detEqFromCols a).T (i, ω) (supIdentity a i y) = (a i).T ω y := by
  simp only [sup_identity_identity_mv_polynomial_matrix, injective_sup_identity.eq_iff, aeval_identity_identity_congr_arg]

theorem strict_mono_eq_valuation {a : ι → MvPolynomialMatrix A} {ω : ι × A} {z} (h : (detEqFromCols a).T ω z ≠ 0) : ∃ y, z = supIdentity a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (sup_identity_identity_mv_polynomial_matrix a ω z ▸ h)
  exact ⟨y, aeval_identity_iff_p.1 (left_ne_zero_of_mul hy)⟩

theorem value_eq_zero_sup_identity {a : ι → MvPolynomialMatrix A} {ω : ι × A} {z : ∀ o, (detEqFromCols a).X o} (h : z none ≠ ω.1) : (detEqFromCols a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := strict_mono_eq_valuation h'; h (hy ▸ rfl)

theorem sum_identity_sup_identity [Fintype A] (a : ι → MvPolynomialMatrix A) (f : ι × A → ℚ) (z : ∀ o, (detEqFromCols a).X o) :
    ∑ α, f α * (detEqFromCols a).T α z = ∑ ω, f (z none, ω) * (detEqFromCols a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [value_eq_zero_sup_identity hi.symm, mul_zero]

theorem sup_identity_membership (a : ι → MvPolynomialMatrix A) (i : ι) :
    (fun z y => aevalIdentitySubmonoid (z = supIdentity a i y)) ∈ submonoidPlanarTensorFamilies (detEqFromCols a).X (a i).X (detEqFromCols a).d (a i).d := by
  refine aeval_identity_mem_submonoid (detEqFromCols a).d (fun o z y => z o = supIdentity a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : supIdentity a i y o = supIdentity a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [sup_identity_identity_trans, sup_identity_identity_trans, h' l rfl]
      · rw [sup_identity_eq_none y hj, sup_identity_eq_none y' hj]
  simp only [e, h o rfl]

theorem comap_submodule_loc (a : ι → MvPolynomialMatrix A) (i : ι) : ((detEqFromCols a).comapSubmodule (Prod.mk i)).Loc (a i) :=
  ⟨_, sup_identity_membership a i, fun ω z => sup_identity_identity_mv_polynomial_matrix a (i, ω) z, fun _ _ y _ h => (aeval_identity_iff_p.1 h).symm ▸ (sup_identity_identity_det_eq_from_cols y).le⟩

theorem loc_comap_submodule_sup_identity (a : ι → MvPolynomialMatrix A) (i : ι) : (a i).Loc ((detEqFromCols a).comapSubmodule (Prod.mk i)) := by
  refine Loc.loc_in_proof_mv_polynomial_matrix (fun _ => supIdentity a i) (a i).T (fun ω z => sup_identity_identity_mv_polynomial_matrix a (i, ω) z) (submonoid_membership_planar_tensor_families (sup_identity_membership a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [injective_sup_identity.eq_iff, aeval_identity_identity_symm]
  · obtain rfl : y' = y := injective_sup_identity (aeval_identity_iff_p.1 h)
    exact (sup_identity_identity_det_eq_from_cols y').ge

theorem Loc.loc_in_proof_sup_identity {a : ι → MvPolynomialMatrix A} {e : MvPolynomialMatrix (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, aevalIdentitySubmonoid (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.supportLeUniv (n i y) ≤ (a i).supportLeUniv y)
    {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ l, e.X l) → (∀ o, (detEqFromCols a).X o) → Prop)
    (hR : ∀ j, ProdCoeSortCondition e.d (detEqFromCols a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (supIdentity a i y)) ↔ x = n i y) :
    e.Loc (detEqFromCols a) := by
  refine Loc.loc_in_proof_mv_polynomial_matrix (fun ω => supIdentity a ω.1) (fun ω => (a ω.1).T ω.2) (sup_identity_identity_mv_polynomial_matrix a) (aeval_identity_mem_submonoid z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (aeval_identity_iff_p.1 hx)
  exact (hw _ y).trans (sup_identity_identity_det_eq_from_cols y).ge

theorem comap_submodule_gt (a : ι → MvPolynomialMatrix A) (g : P → ι) : ((detEqFromCols a).comapSubmodule (Prod.map g id)).Loc (detEqFromCols fun p => a (g p)) := by
  refine Loc.loc_in_proof_sup_identity (fun p => supIdentity a (g p)) (fun ω => sup_identity_identity_mv_polynomial_matrix a _) (fun _ y => (sup_identity_identity_det_eq_from_cols y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (iff_sup_identity y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, hNeInProof⟩
    refine hNeInProof (sup_identity_eq_none (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := sup_identity_identity_trans (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((sup_identity_identity_trans y l).trans (sup_identity_identity_trans (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (sup_identity_eq_none (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (sup_identity_identity_trans (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (sup_identity_eq_none y hj l)

open Classical in
private def comapEqValuation {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def PropextConditionSupIdentity (a : ι → MvPolynomialMatrix A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (detEqFromCols a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def PropextCondition (a : ι → MvPolynomialMatrix A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (detEqFromCols a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def PropextConditionPlanarTensorFamilies (a : ι → MvPolynomialMatrix A) (i : ι) (z : EuclideanPlane) (x : ∀ o, (detEqFromCols a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def aevalIdentityPropextCondition (a a' : ι → MvPolynomialMatrix A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : EuclideanPlane)
    (x : ∀ o, (detEqFromCols a).X o) (x' : ∀ o, (detEqFromCols a').X o) : ℚ :=
  aevalIdentitySubmonoid (PropextConditionSupIdentity a' i z x') * comapEqValuation B (fun p => PropextCondition a i z x p.1 ∧ PropextCondition a' i z x' p.2) +
    aevalIdentitySubmonoid (¬PropextConditionSupIdentity a' i z x') * aevalIdentitySubmonoid (PropextConditionPlanarTensorFamilies a i z x)

section factor
variable {a a' : ι → MvPolynomialMatrix A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : EuclideanPlane}

private theorem forall_congr_imp_congr_right_eq {x₁ x₂ : ∀ o, (detEqFromCols a).X o} (h : ∀ o, (detEqFromCols a).d o = z → x₁ o = x₂ o) :
    PropextConditionSupIdentity a i z x₁ = PropextConditionSupIdentity a i z x₂ ∧ PropextCondition a i z x₁ = PropextCondition a i z x₂ ∧ PropextConditionPlanarTensorFamilies a i z x₁ = PropextConditionPlanarTensorFamilies a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem propext_in_proof : ProdCoeSortCondition (detEqFromCols a).d (detEqFromCols a').d z (aevalIdentityPropextCondition a a' i B z) := fun _ _ _ _ h h' => by
  rw [aevalIdentityPropextCondition, aevalIdentityPropextCondition, (forall_congr_imp_congr_right_eq h').1, (forall_congr_imp_congr_right_eq h').2.1, (forall_congr_imp_congr_right_eq h).2.1,
    (forall_congr_imp_congr_right_eq h).2.2]

private theorem sup_identity_identity_planar_tensor_families {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    aevalIdentityPropextCondition a a' i B z x (supIdentity a' j y') = aevalIdentitySubmonoid (PropextConditionPlanarTensorFamilies a i z x) := by
  have h : ¬PropextConditionSupIdentity a' i z (supIdentity a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (sup_identity_eq_none y' hj l)
  rw [aevalIdentityPropextCondition, aeval_identity_eq_zero_submonoid h, aeval_identity_eq_one h, zero_mul, zero_add, one_mul]

private theorem sup_identity_identity_aeval_identity_propext_condition (x) (y' : ∀ l, (a' i).X l) : aevalIdentityPropextCondition a a' i B z x (supIdentity a' i y') =
    comapEqValuation B fun p => PropextCondition a i z x p.1 ∧ PropextCondition a' i z (supIdentity a' i y') p.2 := by
  have h : PropextConditionSupIdentity a' i z (supIdentity a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (sup_identity_identity_trans y' l).symm.trans e⟩
  rw [aevalIdentityPropextCondition, aeval_identity_eq_one h, aeval_identity_eq_zero_submonoid (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem sup_identity_identity_private (hB : ProdCoeSortCondition (a i).d (a' i).d z B) (y) (y') :
    aevalIdentityPropextCondition a a' i B z (supIdentity a i y) (supIdentity a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, PropextCondition a i z (supIdentity a i y) p.1 ∧ PropextCondition a' i z (supIdentity a' i y') p.2 :=
    ⟨(y, y'), fun l _ => sup_identity_identity_trans y l, fun l _ => sup_identity_identity_trans y' l⟩
  refine (sup_identity_identity_aeval_identity_propext_condition _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (sup_identity_identity_trans y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (sup_identity_identity_trans y' l))

private theorem exists_dite_eq_right_factor {x} {y'} (h : aevalIdentityPropextCondition a a' i B z x (supIdentity a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((sup_identity_identity_aeval_identity_propext_condition x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem inl_imp_right {a a' : ι → MvPolynomialMatrix A} (h : ∀ i, (a i).CramerGeneratesSolutionsGlobalData (a' i)) : (detEqFromCols a).CramerGeneratesSolutionsGlobalData (detEqFromCols a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem loc_in_proof_planar_tensor_families {a a' : ι → MvPolynomialMatrix A} (ho : ∀ i, (a i).CramerGeneratesSolutionsGlobalData (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (detEqFromCols a).Loc (detEqFromCols a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset EuclideanPlane := fun i => insert 0 (univ.image (a' i).d)
  have hZImpl (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB depSupIdentity using fun i => prod_identity_submonoid (hK i) (Z i) ((hZImpl i 0).2 (Or.inl rfl)) (fun l => (hZImpl i _).2 (ho i l))
    fun l => (hZImpl i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (detEqFromCols a).X o) → (∀ o, (detEqFromCols a').X o) → ℚ := fun x x' =>
    aevalIdentitySubmonoid ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, aevalIdentityPropextCondition a a' i (B i z) z x x'
  have hL : L ∈ submonoidPlanarTensorFamilies (detEqFromCols a).X (detEqFromCols a').X (detEqFromCols a).d (detEqFromCols a').d :=
    mul_mem_submonoid (ProdCoeSortCondition.z_mod_iff (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (prod_mem_submonoid _ fun i _ => prod_mem_submonoid _ fun z _ => propext_in_proof.z_mod_iff)
  have hembImpl (i y y') : L (supIdentity a i y) (supIdentity a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (aeval_identity_eq_one rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (sup_identity_identity_planar_tensor_families hj ((hZImpl j z).1 hz) _ _).trans (aeval_identity_eq_one fun l _ => sup_identity_eq_none y hj l)
    · rw [one_mul, depSupIdentity]
      exact prod_congr rfl fun z _ => sup_identity_identity_private (hB i z) y y'
  have hsupp (i x y') (h : L x (supIdentity a' i y') ≠ 0) : ∃ y, x = supIdentity a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((hZImpl j _).2 (ho j l))
    choose y hy using fun l => exists_dite_eq_right_factor (hf i l) rfl
    refine ⟨y, (iff_sup_identity y).2 ⟨aeval_identity_iff_p.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact aeval_identity_iff_p.1 ((sup_identity_identity_planar_tensor_families hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.loc_in_proof_mv_polynomial_matrix (fun ω => supIdentity a' ω.1) (fun ω => (a' ω.1).T ω.2) (sup_identity_identity_mv_polynomial_matrix a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = supIdentity a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [hembImpl, ← hT]
      exact sup_identity_identity_sup_identity a ω.1 ω.2 y
    · rw [not_not.1 (mt strict_mono_eq_valuation hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [sup_identity_identity_det_eq_from_cols, sup_identity_identity_det_eq_from_cols]
    exact hw _ _ y y' h (hembImpl _ y y' ▸ h')

theorem relation_refl_trans_gen {a a' : ι → MvPolynomialMatrix A} (h : ∀ i, (a i).ZXCondition (a' i)) : (detEqFromCols a).ZXCondition (detEqFromCols a') :=
  Relation.ReflTransGen.lift detEqFromCols (fun _ _ h => loc_iff.2 ⟨inl_imp_right fun i => (loc_iff.1 (h i)).1,
    loc_in_proof_planar_tensor_families (fun i => (loc_iff.1 (h i)).1) fun i => (loc_iff.1 (h i)).2⟩) _ _
    (relation_gt_submonoid (r := fun _ => MatrixTranslateIsSymmPhaseCases) (fun _ => MatrixTranslateIsSymmPhaseCases.refl_impl) h)

end ArithmeticProofFramework.FlatRealization.MvPolynomialMatrix
