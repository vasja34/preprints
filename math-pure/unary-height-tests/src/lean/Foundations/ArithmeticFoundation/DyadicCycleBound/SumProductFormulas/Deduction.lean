-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.LowOrbitRangeActionData

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma DepSubmoduleSubgroupEquivDepData.isomorphic_impl_isomorphic {p : FrameFrameNormData} {k : ℕ} {X X' R : Type} [Fintype X] [Fintype X'] [Fintype R] {f : X → SubmoduleAddMonoidAlgebraFrame}
    {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → SubmoduleAddMonoidAlgebraFrame} (H : DepSubmoduleSubgroupEquivDepData p k f lab V) (e : X' ≃ X) :
    DepSubmoduleSubgroupEquivDepData p k (fun x => f (e x)) lab fun κ x => V κ (e x) := by
  refine ⟨H.1, fun Q _ hQ L hL hn => ?_⟩
  let E : (Q → X') ≃ (Q → X) := Equiv.piCongrRight fun _ => e
  have key := H.2 Q hQ (fun x => L (E.symm x)) (fun x => hL _) (by rwa [E.symm.sum_comp fun x => idealEqLog p.frameInProof.D (L x)])
  rw [← E.sum_comp, ← E.sum_comp] at key
  simp only [Equiv.symm_apply_apply] at key
  exact key

namespace GetRightGetLeftTheory
variable {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition S inrInl subgroupInProof : Type} {l : ℕ}

abbrev ExplicitConstantsFormCarrier (S submoduleSlotsIdle : Type) (l : ℕ) := Bool × S × BinaryVector l ⊕ submoduleSlotsIdle × BinaryVector l

def name (nm : S → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition)) : ExplicitConstantsFormCarrier S submoduleSlotsIdle l → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition) × BinaryVector l :=
  Sum.elim (fun a => (cond a.1 (nm a.2.1) none, a.2.2)) fun a => (some (.inl a.1), a.2)

def pairIndicatorIdentity (v : S → SubmoduleIdealMvPowerSeries l) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) : ExplicitConstantsFormCarrier S submoduleSlotsIdle l → F :=
  Sum.elim (fun a => cond a.1 (v a.2.1 a.2.2) 0) fun a => x a.1 a.2

def DeductionImpl (nm : S → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition)) (v : S → SubmoduleIdealMvPowerSeries l) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) : Prop :=
  ∀ a b : ExplicitConstantsFormCarrier S submoduleSlotsIdle l, name nm a = name nm b → pairIndicatorIdentity v x a = pairIndicatorIdentity v x b

lemma deduction_gt_elim (nm : S → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition)) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) (y : submoduleMatrixSubmoduleSubmoduleCondition → SubmoduleIdealMvPowerSeries l) :
    DeductionImpl nm (fun s => (nm s).elim 0 (Sum.elim x y)) x := by
  have key : ∀ a : ExplicitConstantsFormCarrier S submoduleSlotsIdle l, pairIndicatorIdentity (fun s => (nm s).elim 0 (Sum.elim x y)) x a =
      (name nm a).1.elim 0 (Sum.elim x y) (name nm a).2 := by
    rintro (⟨_ | _, s, p⟩ | ⟨o, p⟩) <;> rfl
  intro a b h
  rw [key, key, h]

lemma DeductionImpl.inl_mem_cone {nm : S → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition)} {v : S → SubmoduleIdealMvPowerSeries l} {x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l} (h : DeductionImpl nm v x) :
    ∃ y : submoduleMatrixSubmoduleSubmoduleCondition → SubmoduleIdealMvPowerSeries l, (∀ t, (∀ s, nm s ≠ some (.inr t)) → y t = 0) ∧ ∀ s, v s = (nm s).elim 0 (Sum.elim x y) := by
  refine ⟨fun t => if ht : ∃ s, nm s = some (.inr t) then v ht.choose else 0,
    fun t ht => dite_eq_right (not_exists.2 ht), fun s => funext fun p => ?_⟩
  rcases hs : nm s with _ | o | t
  · exact h (.inl (true, s, p)) (.inl (false, s, p)) (Prod.ext hs rfl)
  · exact h (.inl (true, s, p)) (.inr (o, p)) (Prod.ext hs rfl)
  · have ht : ∃ s, nm s = some (.inr t) := ⟨s, hs⟩
    simp only [Option.elim_some, Sum.elim_inr, dite_eq_left ht]
    exact h (.inl (true, s, p)) (.inl (true, ht.choose, p)) (Prod.ext (hs.trans ht.choose_spec.symm) rfl)

def encodeBoundMaskedFourVertexModel (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F) (n : Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition) × BinaryVector l) :
    (inrInl ⊕ subgroupInProof) ⊕ Fin l → F :=
  Sum.elim (Sum.elim (algebraMapInProof (n.1.bind Sum.getLeft?)) (padicIntDistinct (n.1.bind Sum.getRight?))) n.2

lemma injective_encode_bound (algebraMapInProof : Option submoduleSlotsIdle ↪ (inrInl → F)) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (subgroupInProof → F)) :
    (encodeBoundMaskedFourVertexModel (l := l) algebraMapInProof padicIntDistinct).Injective := by
  rintro ⟨n, p⟩ ⟨n', p'⟩ h
  have h1 := algebraMapInProof.injective (funext fun k => congrFun h (.inl (.inl k)))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inl (.inr k)))
  refine Prod.ext ?_ (funext fun k => congrFun h (.inr k))
  rcases n with _ | _ | _ <;> rcases n' with _ | _ | _ <;> simp_all

variable {matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer : Type}

def submoduleDeduction (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) : Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition) :=
  (tg s.1 s.2).map (Sum.map id Prod.fst)

lemma submodule_iff_inr {tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)} {t : submoduleMatrixSubmoduleSubmoduleCondition} :
    (∀ s, submoduleDeduction tg s ≠ some (.inr t)) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := by
  refine ⟨fun h b j s e => h (j, s) (by simp [submoduleDeduction, e]), fun h ⟨j, s⟩ e => ?_⟩
  rcases hs : tg j s with _ | o | ⟨t', b⟩ <;> simp [submoduleDeduction, hs] at e
  exact h b j s (e ▸ hs)

lemma submodule_eq_elim_deduction (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) (y : submoduleMatrixSubmoduleSubmoduleCondition → SubmoduleIdealMvPowerSeries l) (j : matrixSubmoduleCenterInvariant) (s : submoduleMatchingTransfer) :
    (submoduleDeduction tg (j, s)).elim 0 (Sum.elim x y) = (tg j s).elim 0 (Sum.elim x fun t => y t.1) := by
  unfold submoduleDeduction
  rcases tg j s with _ | _ | _ <;> rfl

def cardLeN (w : matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) → F) (s : matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) : SubmoduleIdealMvPowerSeries l := fun p => w (s.1, .inr (s.2, p))

def CombBoxCondition (leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F) (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l)
    (w : matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) → F) : Prop :=
  (∀ k : matrixSubmoduleCenterInvariant × Ls, w (k.1, .inl k.2) = leCiSupBddAboveRangeLe k.1 k.2) ∧ DeductionImpl (submoduleDeduction tg) (cardLeN w) x

lemma sum_identity_deduction [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype matrixSubmoduleCenterInvariant] [Fintype Ls] [Fintype submoduleMatchingTransfer] {E : (Ls ⊕ submoduleMatchingTransfer × BinaryVector l → F) → SubmoduleAddMonoidAlgebraFrame}
    {leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F} {tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)} {v : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame} (h : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
    (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l) : v x = ∑ w, adjoinEqTop (CombBoxCondition leCiSupBddAboveRangeLe tg x w) * ∏ j, E fun i => w (j, i) := by
  rw [h.2.2]
  simp only [← submodule_iff_inr, ← submodule_eq_elim_deduction]
  refine sum_identity_power_estimates (fun y k => Sum.elim (leCiSupBddAboveRangeLe k.1) (fun p => (submoduleDeduction tg (k.1, p.1)).elim 0 (Sum.elim x y) p.2) k.2)
    (fun y _ => ⟨⟨fun _ => rfl, deduction_gt_elim _ x y⟩, rfl⟩) (fun y y' hy hy' e => funext fun t => ?_) fun w hw => ?_
  · by_cases ht : ∀ s, submoduleDeduction tg s ≠ some (.inr t)
    · rw [hy t ht, hy' t ht]
    · push Not at ht
      obtain ⟨⟨j, s⟩, ht⟩ := ht
      funext p
      simpa [ht] using congrFun e (j, .inr (s, p))
  · obtain ⟨y, hy, hvImpl⟩ := hw.2.inl_mem_cone
    refine ⟨y, hy, funext ?_⟩
    rintro ⟨j, i | ⟨s, p⟩⟩
    exacts [(hw.1 (j, i)).symm, (congrFun (hvImpl (j, s)) p).symm]

abbrev ElimCondInlCondition (matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer inrInl subgroupInProof : Type) := matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × (inrInl ⊕ subgroupInProof ⊕ Unit))

def subRoleTag (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (c : ElimCondInlCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer inrInl subgroupInProof → F) : ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l → (inrInl ⊕ subgroupInProof) ⊕ Fin l → F :=
  Sum.elim (fun a => Sum.elim (fun k => cond a.1 (c (a.2.1.1, .inr (a.2.1.2, k.map id .inl))) 0) a.2.2)
    fun a => Sum.elim (Sum.elim (algebraMapInProof (some a.1)) 0) a.2

lemma algebra_map_eq_encode_bound {algebraMapInProof : Option submoduleSlotsIdle → inrInl → F} {padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F} (h0 : algebraMapInProof none = 0) (h0Impl : padicIntDistinct none = 0)
    (leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F) (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (a : ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) :
    subRoleTag algebraMapInProof (elimAlgebraMapLowOrbitRangeActionData algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg) a = encodeBoundMaskedFourVertexModel algebraMapInProof padicIntDistinct (name (submoduleDeduction tg) a) := by
  funext k
  rcases a with ⟨_ | _, ⟨j, s⟩, p⟩ | ⟨o, p⟩ <;> rcases k with (k | k) | k <;>
    simp [subRoleTag, encodeBoundMaskedFourVertexModel, name, submoduleDeduction, elimAlgebraMapLowOrbitRangeActionData, h0, h0Impl]
  all_goals rcases tg j s with _ | _ | _ <;> rfl

def MatrixSubmoduleInlCondition (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (c : ElimCondInlCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer inrInl subgroupInProof → F) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l)
    (w : matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) → F) : Prop :=
  (∀ k : matrixSubmoduleCenterInvariant × Ls, w (k.1, .inl k.2) = c (k.1, .inl k.2)) ∧
    ∀ a b : ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l, subRoleTag algebraMapInProof c a = subRoleTag algebraMapInProof c b → pairIndicatorIdentity (cardLeN w) x a = pairIndicatorIdentity (cardLeN w) x b

lemma algebra_map_iff_deduction {algebraMapInProof : Option submoduleSlotsIdle ↪ (inrInl → F)} {padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (subgroupInProof → F)} (h0 : algebraMapInProof none = 0) (h0Impl : padicIntDistinct none = 0)
    (leCiSupBddAboveRangeLe : matrixSubmoduleCenterInvariant → Ls → F) (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (x : submoduleSlotsIdle → SubmoduleIdealMvPowerSeries l)
    (w : matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) → F) : MatrixSubmoduleInlCondition algebraMapInProof (elimAlgebraMapLowOrbitRangeActionData algebraMapInProof padicIntDistinct leCiSupBddAboveRangeLe tg) x w ↔ CombBoxCondition leCiSupBddAboveRangeLe tg x w := by
  simp only [MatrixSubmoduleInlCondition, algebra_map_eq_encode_bound h0 h0Impl, (injective_encode_bound algebraMapInProof padicIntDistinct).eq_iff]
  rfl

lemma algebra_map_gt_deduction [Fintype submoduleSlotsIdle] [Fintype matrixSubmoduleCenterInvariant] [Fintype Ls] [Fintype submoduleMatchingTransfer] [Fintype inrInl] [Fintype subgroupInProof] {ι : Type} {σ : ℕ}
    (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (rc : ElimCondInlCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer inrInl subgroupInProof → ι) (submatrixInProof : submoduleSlotsIdle × BinaryVector l → ι)
    (rw : matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) → ι) (hσ : card (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) ≤ 2 ^ σ) :
    SubmoduleValCondition (card (matrixSubmoduleCenterInvariant × Ls) + 1000 * card (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) * (card inrInl + card subgroupInProof + l + 2) * (σ + 1) ^ 2)
      fun z : ι → F => adjoinEqTop (MatrixSubmoduleInlCondition algebraMapInProof (fun k => z (rc k)) (fun o p => z (submatrixInProof (o, p))) fun k => z (rw k)) := by
  let := Val.aevalEqZeroSValid
  have cons := cons_mv_polynomial ι (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) ((inrInl ⊕ subgroupInProof) ⊕ Fin l) Unit σ (fun z => subRoleTag algebraMapInProof fun k => z (rc k))
    (fun z a _ => pairIndicatorIdentity (cardLeN fun k => z (rw k)) (fun o p => z (submatrixInProof (o, p))) a) hσ ?_ ?_
  · refine submodule_in_proof_const (submodule_in_proof_arg_comp (submodule_gt_host (submodule_gt fun k : matrixSubmoduleCenterInvariant × Ls => submodule_gt_arg_comp (CompCondition.exists_arithmetic_abelian_heights (rw (k.1, .inl k.2)))
      (CompCondition.exists_arithmetic_abelian_heights (rc (k.1, .inl k.2))) (CompCondition.exists_arithmetic_abelian_heights (rc (k.1, .inl k.2))) fun a b _ => a = b) cons) (by simp))
      fun z => propext_exacts_eq ?_
    simp only [MatrixSubmoduleInlCondition, funext_iff (α := Unit), forall_const]
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) k
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _ <;> rcases k with k | k
      exacts [CompCondition.const _, CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _, CompCondition.const _]
    · have : Nonempty ι := ⟨submatrixInProof (o, p)⟩
      exact CompCondition.const _
  · rintro (⟨b, s, p⟩ | ⟨o, p⟩) _
    · have : Nonempty ι := ⟨rw (s.1, .inr (s.2, p))⟩
      rcases b with _ | _
      exacts [CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _]
    · exact CompCondition.exists_arithmetic_abelian_heights _

lemma card_bound_deduction_sum_product_formulas [Fintype submoduleSlotsIdle] [Fintype matrixSubmoduleCenterInvariant] [Fintype Ls] [Fintype submoduleMatchingTransfer] :
    card (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) ≤ 2 * (card matrixSubmoduleCenterInvariant * card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) + card (submoduleSlotsIdle × BinaryVector l)) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, mul_add, mul_assoc]
  omega

lemma card_bound_deduction [Fintype matrixSubmoduleCenterInvariant] [Fintype Ls] [Fintype submoduleMatchingTransfer] (Λ : ℕ) :
    card (ElimCondInlCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer (Fin Λ) (Fin Λ)) ≤ card matrixSubmoduleCenterInvariant * card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) * (2 * Λ + 1) := by
  have hS : card submoduleMatchingTransfer ≤ card submoduleMatchingTransfer * card (BinaryVector l) := Nat.le_mul_of_pos_right _ Fintype.card_pos
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [mul_assoc, add_mul]
  exact Nat.mul_le_mul_left _ (add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul hS (by omega)))

lemma card_le_pow [Fintype submoduleSlotsIdle] [Fintype matrixSubmoduleCenterInvariant] [Fintype Ls] [Fintype submoduleMatchingTransfer] (Λ : ℕ) :
    card (ElimCondInlCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer (Fin Λ) (Fin Λ)) + (card (matrixSubmoduleCenterInvariant × Ls) +
      1000 * card (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2) ≤
      10 ^ 6 * (card matrixSubmoduleCenterInvariant * card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) + card (submoduleSlotsIdle × BinaryVector l) + 1) * (Λ + l + 1) ^ 3 := by
  obtain ⟨n, hn⟩ : ∃ n, n = card matrixSubmoduleCenterInvariant * card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) + card (submoduleSlotsIdle × BinaryVector l) + 1 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Λ + l + 1 := ⟨_, rfl⟩
  have hMBound : m ≤ m ^ 3 := Nat.le_self_pow (by omega) _
  have h1 : card (ElimCondInlCondition matrixSubmoduleCenterInvariant Ls submoduleMatchingTransfer (Fin Λ) (Fin Λ)) ≤ n * (2 * m ^ 3) :=
    (card_bound_deduction (l := l) Λ).trans (Nat.mul_le_mul (by omega) (by omega))
  have h2 : card (matrixSubmoduleCenterInvariant × Ls) ≤ n * m ^ 3 := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))
    rw [hn, Fintype.card_prod, Fintype.card_sum, mul_add]
    omega
  have h3 : 1000 * card (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) * (Λ + Λ + l + 2) * (Λ + 1) ^ 2 ≤ 1000 * (2 * n) * (2 * m) * m ^ 2 := by
    have := card_bound_deduction_sum_product_formulas (submoduleSlotsIdle := submoduleSlotsIdle) (matrixSubmoduleCenterInvariant := matrixSubmoduleCenterInvariant) (Ls := Ls) (submoduleMatchingTransfer := submoduleMatchingTransfer) (l := l)
    gcongr <;> omega
  rw [← hn, ← hm]
  calc _ ≤ n * (2 * m ^ 3) + (n * m ^ 3 + 1000 * (2 * n) * (2 * m) * m ^ 2) := add_le_add h1 (add_le_add h2 h3)
    _ = 4003 * (n * m ^ 3) := by ring
    _ ≤ 10 ^ 6 * (n * m ^ 3) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

lemma inl_gt [Fintype submoduleSlotsIdle] [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype matrixSubmoduleCenterInvariant] [Fintype Ls] [Fintype submoduleMatchingTransfer] {R X : Type} {Λ s : ℕ}
    (e : X ≃ submoduleSlotsIdle × BinaryVector l) {algebraMapInProof : Option submoduleSlotsIdle ↪ (Fin Λ → F)} {padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (Fin Λ → F)} (h0 : algebraMapInProof none = 0)
    (h0Impl : padicIntDistinct none = 0) {leCiSupBddAboveRangeLe : (R → F) → matrixSubmoduleCenterInvariant → Ls → F} {tg : (R → F) → matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)}
    (hF : SubmoduleCard s fun κ => elimAlgebraMapLowOrbitRangeActionData algebraMapInProof padicIntDistinct (leCiSupBddAboveRangeLe κ) (tg κ)) (hΛ : card (ExplicitConstantsFormCarrier (matrixSubmoduleCenterInvariant × submoduleMatchingTransfer) submoduleSlotsIdle l) ≤ 2 ^ Λ) :
    SubmoduleValCondition (s + 10 ^ 6 * (card matrixSubmoduleCenterInvariant * card (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) + card (submoduleSlotsIdle × BinaryVector l) + 1) * (Λ + l + 1) ^ 3)
      fun z : (R ⊕ X) ⊕ matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l) → F => adjoinEqTop (CombBoxCondition (leCiSupBddAboveRangeLe fun r => z (.inl (.inl r)))
        (tg fun r => z (.inl (.inl r))) (fun o p => z (.inl (.inr (e.symm (o, p))))) fun k => z (.inr k)) := by
  let := Val.aevalEqZeroSValid
  have key := SubmoduleCard.use (hF.support_eq_algebra_map (R := (R ⊕ X) ⊕ matrixSubmoduleCenterInvariant × (Ls ⊕ submoduleMatchingTransfer × BinaryVector l)) fun r => .inl (.inl r))
    (algebra_map_gt_deduction algebraMapInProof .inr (fun o => .inl (.inl (.inr (e.symm o)))) (fun k => .inl (.inr k)) hΛ)
  refine submodule_in_proof_const (submodule_in_proof_arg_comp key ?_) fun z => propext_exacts_eq (algebra_map_iff_deduction h0 h0Impl ..).symm
  have := card_le_pow (submoduleSlotsIdle := submoduleSlotsIdle) (matrixSubmoduleCenterInvariant := matrixSubmoduleCenterInvariant) (Ls := Ls) (submoduleMatchingTransfer := submoduleMatchingTransfer) (l := l) Λ
  simp only [Fintype.card_fin]
  rw [add_left_comm]
  exact Nat.add_le_add_left this _

end GetRightGetLeftTheory
end
end ArithmeticProofFramework.DyadicCycleBound
