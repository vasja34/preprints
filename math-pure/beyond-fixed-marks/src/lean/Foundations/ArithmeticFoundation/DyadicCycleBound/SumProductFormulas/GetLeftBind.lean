-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)

noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition : Type}

abbrev SubalgebraInProof (𝓛 : MatrixSubmoduleSrcData) := BinaryVector 𝓛.T × (𝓛.MatrixSubmodule ⊕ Fin 𝓛.matrixValFrameCellsData)
abbrev ElimInrConditionGetLeftBind (𝓛 : MatrixSubmoduleSrcData) := BinaryVector 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition

structure SubmoduleEquivFinInjGetLeftData {matrixSubmoduleCenterInvariant submoduleMatchingTransfer I : Type} (tg : matrixSubmoduleCenterInvariant → submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (equivFinIsomorphic : I → Option submoduleMatrixSubmoduleSubmoduleCondition) : Prop where
  inj : ∀ i i' t, equivFinIsomorphic i = some t → equivFinIsomorphic i' = some t → i = i'
  used : ∀ t, (∃ i, equivFinIsomorphic i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : submoduleSlotsIdle ≃ SubalgebraInProof 𝓛) (equivFinIsomorphic : ElimInrConditionGetLeftBind 𝓛 → Option submoduleMatrixSubmoduleSubmoduleCondition)
def submoduleGetLeftBind (n : 𝓛.MatrixCenterInvariant) : Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (equivFinIsomorphic (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def matrixGetLeftBind (z : submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool) : Option 𝓛.MatrixCenterInvariant :=
  if h : ∃ n, submoduleGetLeftBind ν equivFinIsomorphic n = some z then some h.choose else none
def bindMatrix (leCiSupBddAboveRangeLe : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.Ls → F) (tg : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) : ShapeKindData 𝓛 :=
  ⟨leCiSupBddAboveRangeLe, fun j s => (tg j s).bind (matrixGetLeftBind ν equivFinIsomorphic)⟩
def inlTop (o : Option submoduleSlotsIdle) : F := adjoinEqTop (∃ w : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule, o = some (ν.symm (w.1, .inl w.2)))
def topGetLeftBind (o : SubalgebraInProof 𝓛) : 𝓛.MatrixCenterInvariant := (o.1, o.2.map id .inr)

lemma submodule_eq_inl_get_left_bind (o : submoduleSlotsIdle) : submoduleGetLeftBind ν equivFinIsomorphic (topGetLeftBind (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [submoduleGetLeftBind, topGetLeftBind]
lemma top_in_proof_get_left_bind : (topGetLeftBind (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [topGetLeftBind]

variable {ν equivFinIsomorphic} {leCiSupBddAboveRangeLe : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.Ls → F} {tg : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)} (ho : SubmoduleEquivFinInjGetLeftData tg equivFinIsomorphic)
include ho

lemma n_identity_get_left_bind {n n' z} (h : submoduleGetLeftBind ν equivFinIsomorphic n = some z) (h' : submoduleGetLeftBind ν equivFinIsomorphic n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : submoduleGetLeftBind ν equivFinIsomorphic n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [submoduleGetLeftBind, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : equivFinIsomorphic (g, r) with _ | t <;> rcases e' : equivFinIsomorphic (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma matrix_iff_submodule {z n} : matrixGetLeftBind ν equivFinIsomorphic z = some n ↔ submoduleGetLeftBind ν equivFinIsomorphic n = some z := by
  unfold matrixGetLeftBind
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (n_identity_get_left_bind ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma bind_matrix_iff_submodule_get_left_bind {j s n} : (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ submoduleGetLeftBind ν equivFinIsomorphic n = some z := by
  simp only [bindMatrix, Option.bind_eq_some_iff, matrix_iff_submodule ho]

lemma matrix_eq_top_get_left_bind (o : submoduleSlotsIdle) : matrixGetLeftBind ν equivFinIsomorphic (.inl o) = some (topGetLeftBind (ν o)) := (matrix_iff_submodule ho).2 (submodule_eq_inl_get_left_bind ..)
lemma matrix_eq_inr {i t} (h : equivFinIsomorphic i = some t) (b) :
    matrixGetLeftBind ν equivFinIsomorphic (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (matrix_iff_submodule ho).2 (by simp [submoduleGetLeftBind, h])

variable [Fintype submoduleMatrixSubmoduleSubmoduleCondition] {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} {v : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) → SubmoduleAddMonoidAlgebraFrame} (hw : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
include hw

omit ho in
lemma j_identity_get_left_bind {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma equiv_fin_iff_inr (t b) : (∃ i, equivFinIsomorphic i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma exists_submodule_get_left_bind {n z} (h : submoduleGetLeftBind ν equivFinIsomorphic n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (equiv_fin_iff_inr ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [submoduleGetLeftBind] at h
    exact ⟨_, h.1⟩

lemma bind_matrix_identity {j s n} (h : (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).src j s = some n) :
    (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = some j.2.1 := by
  have e : ∃ p : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer, (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (bind_matrix_iff_submodule_get_left_bind ho).1 h
  obtain ⟨z', a', b'⟩ := (bind_matrix_iff_submodule_get_left_bind ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [ShapeKindData.matrixSubmoduleSubmodule, dite_eq_left e, (j_identity_get_left_bind hw a a').1]

lemma bind_matrix_iff_submodule {n} : (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = none ↔ submoduleGetLeftBind ν equivFinIsomorphic n = none := by
  rcases e : submoduleGetLeftBind ν equivFinIsomorphic n with _ | z
  · simp [ShapeKindData.matrixSubmoduleSubmodule, bind_matrix_iff_submodule_get_left_bind ho, e]
  · obtain ⟨j, s, h⟩ := exists_submodule_get_left_bind ho hw e
    simp [bind_matrix_identity ho hw ((bind_matrix_iff_submodule_get_left_bind ho).2 ⟨z, h, e⟩)]

lemma submodule_identity_get_left_bind {n c} (h : (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = submoduleGetLeftBind ν equivFinIsomorphic n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (bind_matrix_iff_submodule (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := exists_submodule_get_left_bind ho hw e
  exact ⟨j, s, Option.some.inj ((bind_matrix_identity ho hw ((bind_matrix_iff_submodule_get_left_bind ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma inl_top_le_pow : ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer | inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.MatrixSubmoduleCenterInvariant)]
  have k : ∀ p : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer, ∃ w : Option (BinaryVector 𝓛.T × 𝓛.MatrixSubmodule), inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : inlTop ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := p_iff.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (j_identity_get_left_bind hw b b').1 (j_identity_get_left_bind hw b b').2

lemma bind_matrix_le_inl_top (c) : #{o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule | (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule (o.1, .inl o.2) = some c} ≤
    ∑ a : BinaryVector 𝓛.T × 𝓛.TwoNegCondition, wt fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : BinaryVector 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (BinaryVector 𝓛.T × 𝓛.TwoNegCondition) × 𝓛.submoduleMatchingTransfer | inlTop ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := BinaryVector 𝓛.T × 𝓛.TwoNegCondition)]
  rw [e, ← card_image_of_injective _ (f := fun o : BinaryVector 𝓛.T × 𝓛.MatrixSubmodule =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := submodule_identity_get_left_bind ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact p_iff.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma bind_matrix_equiv_fin (h4 : card 𝓛.submoduleMatchingTransfer ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : BinaryVector 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.submoduleMatchingTransfer) :
    (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).SubringLamCondition := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (bind_matrix_iff_submodule_get_left_bind ho).1 h
    obtain ⟨z', a', b'⟩ := (bind_matrix_iff_submodule_get_left_bind ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact j_identity_get_left_bind hw a a'
  · simp [bind_matrix_iff_submodule ho hw, submoduleGetLeftBind]
  · simp [bind_matrix_iff_submodule ho hw, submoduleGetLeftBind]
  · simp [bind_matrix_iff_submodule ho hw, submoduleGetLeftBind]
  · refine (bind_matrix_le_inl_top ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := inl_top_le_pow (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma bind_matrix_identity_get_left_bind (w : SubalgebraInProof 𝓛 → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) : (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, equivFinIsomorphic i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (equiv_fin_iff_inr ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (equiv_fin_iff_inr ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : ElimInrConditionGetLeftBind 𝓛, (bindMatrix ν equivFinIsomorphic leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule (i.1, .inr (.inl (i.2, false))) = none ↔ equivFinIsomorphic i = none :=
    fun i => by simp [bind_matrix_iff_submodule ho hw, submoduleGetLeftBind]
  rw [hw.2.2, ShapeKindData.val]
  simp only [un, cn]
  refine (sum_identity_power_estimates (fun y i => (equivFinIsomorphic i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [bindMatrix]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, matrix_eq_top_get_left_bind ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (equiv_fin_iff_inr ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, matrix_eq_inr ho hi]
      simp [hi]
  · by_cases q : ∃ i, equivFinIsomorphic i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, equivFinIsomorphic i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : equivFinIsomorphic i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, equivFinIsomorphic i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
