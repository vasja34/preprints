-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialEqAeval
public import ArithmeticFoundation.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def elimBlank (a : ι → MvPolynomialMatrix A) : PostCarrierPostNode where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  hBlankEqZero _ := rfl

@[reducible] def aevalIdentityElimBlankElim (a : ι → MvPolynomialMatrix A) (v : Matrix ρ ι ℚ) : SubringIsomorphic (elimBlank a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * KroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).finsuppStrictBound

def cardOrderEmbOfFin (ρ A : Type) [Fintype A] (c : ℝ) : ρ → MvPolynomialMatrix A := fun _ => (MvPolynomialMatrix.sub_polynomial_matrix_congruence A).up c

open Classical in
def recElimBlankElim (c : ℝ) (k : ρ × A) : ∀ l, (MvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem injective_rec (c : ℝ) : Function.Injective (recElimBlankElim (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, recElimBlankElim c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem rec_eq_one (c : ℝ) (k : ρ × A) : (MvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T k (recElimBlankElim c k) = 1 := by
  refine (ite_eq_left rfl).trans ((arithmetic_action_identity_arithmetic_action (X := fun r => (cardOrderEmbOfFin ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem j_identity_elim_blank_elim {c : ℝ} {k : ρ × A} {z} (h : (MvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).T k z ≠ 0) : z = recElimBlankElim c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := ite_ne_right_iff_exists_ne_zero_of_sum_ne_ne h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → MvPolynomialMatrix A) (v : Matrix ρ ι ℚ)

def adjoinIdentityElimBlankElim (i : ι) (k : ρ × A) (x : ∀ l, (elimBlank a).X l) : ∀ l, (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).X l :=
  Sum.rec (recElimBlankElim c k) (Option.rec i x)

theorem adjoin_identity_eq_inl_exp_identity (i k x) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).T (adjoinIdentityElimBlankElim s c a v i k x) = (aevalIdentityElimBlankElim a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (injective_rec c (j_identity_elim_blank_elim h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (rec_eq_one c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem z_eq_adjoin_identity (z) (h : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).T z ≠ 0) : ∃ i k x, z = adjoinIdentityElimBlankElim s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := j_identity_elim_blank_elim (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem adjoin_identity_eq_elim_blank (i k x) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).supportLeUniv (adjoinIdentityElimBlankElim s c a v i k x) =
    c + ((a i).finsuppStrictBound + ∑ l, (elimBlank a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (MvPolynomialMatrix.detEqFromCols (cardOrderEmbOfFin ρ A c)).wt l (recElimBlankElim c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (recElimBlankElim c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases recElimBlankElim c k (some p) <;> rfl
  have h2 : ∑ l, (MvPolynomialMatrix.detEqFromCols a).wt l (Option.rec (motive := (MvPolynomialMatrix.detEqFromCols a).X) i x l) =
      (a i).finsuppStrictBound + ∑ l, (elimBlank a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem adjoin_identity_eq_exp_elim_blank_elim (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (aevalIdentityElimBlankElim a v).ex F s s G := by
  let b := ((aevalIdentityElimBlankElim a v).recZMod s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.ZXCondition (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v) ∧ (adjoinIdentity s (cardOrderEmbOfFin ρ A c) a v).ZXCondition b := by
    refine push_inj (fun x => adjoinIdentityElimBlankElim s c a v (x .o) (x .t) fun l => x (.hidImpl l)) ?_ (fun x x' e => ?_)
      (fun x => (adjoin_identity_eq_inl_exp_identity s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (recElimBlankElim c) this) l
      exacts [e .o rfl, e (.hidImpl p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, injective_rec c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := z_eq_adjoin_identity s c a v z hz
      exact ⟨WeierstrassCurveSubmodule.recIsomorphic i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
      refine Eq.trans ?_ (adjoin_identity_eq_elim_blank s c a v i k x).symm
      have := (aevalIdentityElimBlankElim a v).rec_z_mod_eq_sum s s i () k x
      simp only [KroneckerMapTraceEnd.supportLeUniv, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.sum_le_card F hG) (key.1.sum_le_card F hG)).trans (KroneckerMapTraceEnd.exp_identity_eval_eq_zero F _ _)

@[reducible] def subringElimBlank : SubringIsomorphic (elimBlank a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (aevalIdentityElimBlankElim a v).T (SubringIsomorphic.submoduleMembershipSumProductFormulas (elimBlank a) (ρ × A)).T
  w := Sum.elim (aevalIdentityElimBlankElim a v).w fun _ => 0

theorem subring_submodule_membership : (SubringIsomorphic.submoduleMembershipSumProductFormulas (elimBlank a) (ρ × A)).MeasureSubgroupEquivCondition (subringElimBlank a v) :=
  .ite_mul_ite_ne_right_iff .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem inl_eq_aeval_identity : (subringElimBlank a v).intermediateFieldGt .inl = aevalIdentityElimBlankElim a v := rfl

def elimElimBlankElim (ρ : Type) (a : ι → MvPolynomialMatrix A) : ι ⊕ ρ → MvPolynomialMatrix A := Sum.elim a (cardOrderEmbOfFin ρ A 0)

open Classical in
def elimBlankElim (o : ι ⊕ ρ × A) (x : ∀ l, (elimBlank a).X l) : ∀ l, (elimBlank (elimElimBlankElim ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem elim_inl_elim_blank_elim (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    KroneckerMapTraceEnd.recInProof (X := fun i => (a i).X) i T x =
      KroneckerMapTraceEnd.recInProof (X := fun j => (elimElimBlankElim ρ a j).X) (.inl i) T (elimBlankElim a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (arithmetic_action_identity_arithmetic_action h1 hy).trans (arithmetic_action_identity_arithmetic_action (X := fun j => (elimElimBlankElim ρ a j).X) (i := .inl i) (x := y)
      (z := elimBlankElim a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := ite_ne_right_iff_exists_ne_zero_of_sum_ne_ne h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := ite_ne_right_iff_exists_ne_zero_of_sum_ne_ne h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem elim_inr_elim_blank_elim (k : ρ × A) (ω : A) (x) :
    KroneckerMapTraceEnd.recInProof (X := fun j => (elimElimBlankElim ρ a j).X) (.inr k.1) ((MvPolynomialMatrix.sub_polynomial_matrix_congruence A).T ω) (elimBlankElim a (.inr k) x) =
      if k.2 = ω ∧ x = (elimBlank a).blank then 1 else 0 := by
  by_cases hx : x = (elimBlank a).blank
  · refine (arithmetic_action_identity_arithmetic_action (X := fun j => (elimElimBlankElim ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (ite_ne_right_iff_exists_ne_zero_of_sum_ne_ne h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem elim_blank_identity (o : ι ⊕ ρ × A) (x) :
    ∑ l, (elimBlank (elimElimBlankElim ρ a)).wt l (elimBlankElim a o x l) = ∑ l, (elimBlank a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (elimBlankElim a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases elimBlankElim a o x ⟨.inr r, l⟩ <;> rfl

theorem rec_z_mod_zx_condition [DecidableEq ρ] (h : ℝ) :
    ((subringElimBlank a v).recZMod h s).ZXCondition ((aevalIdentityElimBlankElim (elimElimBlankElim ρ a) (Matrix.fromCols v 1)).recZMod h s) := by
  classical
  refine key_prod_ite_zero (fun x => WeierstrassCurveSubmodule.recIsomorphic (Sum.map id Prod.fst (x .o)) () (x .t) (elimBlankElim a (x .o) fun l => x (.hidImpl l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.hidImpl ⟨i, l⟩) rfl,
      congrArg (fun o => elimBlankElim a o (fun l => x₁ (.hidImpl l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (elim_inl_elim_blank_elim a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (elim_inr_elim_blank_elim a k' k.2 x).symm)
      change (SubringIsomorphic.submoduleMembershipSumProductFormulas (elimBlank a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := WeierstrassCurveSubmodule.points_ne_mv_polynomial x
    refine (SubringIsomorphic.rec_z_mod_eq_sum _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (SubringIsomorphic.rec_z_mod_eq_sum _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (elim_blank_identity a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory
