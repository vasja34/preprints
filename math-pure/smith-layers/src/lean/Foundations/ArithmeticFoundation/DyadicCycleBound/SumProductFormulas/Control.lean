-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.GetLeftBind
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.ActUse
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.DisjointUnion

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
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleSlotsIdle submoduleMatrixSubmoduleSubmoduleCondition subgroupInProof ι κ : Type}

def elimEncodeBoundControl (z : Option 𝓛.MatrixCenterInvariant) : Option 𝓛.SubmoduleSubmonoidEnd → F := z.elim 0 fun n k => k.elim 1 (𝓛.encodeBoundMaskedFourVertexModel n)
def elimControl (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (valuationLeOne 𝓛.b c)

lemma injective_encode_bound : (𝓛.encodeBoundMaskedFourVertexModel).Injective := fun _ _ h => Prod.ext (funext fun k => congrFun h (.inl k))
  (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma injective_absurd : (elimEncodeBoundControl (𝓛 := 𝓛)).Injective := by
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (injective_encode_bound (funext fun k => congrFun h (some k)))

def submoduleControl (ν : submoduleSlotsIdle ≃ SubalgebraInProof 𝓛) : Option submoduleSlotsIdle ↪ (Bool ⊕ 𝓛.SubmoduleSubmonoidEnd → F) where
  toFun o k := k.elim (fun b => cond b (elimEncodeBoundControl (o.map fun o => topGetLeftBind (ν o)) none) (inlTop ν o))
    fun k => elimEncodeBoundControl (o.map fun o => topGetLeftBind (ν o)) (some k)
  inj' o o' h := Option.map_injective (top_in_proof_get_left_bind.comp ν.injective) (injective_absurd (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma submodule_eq_zero_control (ν : submoduleSlotsIdle ≃ SubalgebraInProof 𝓛) : submoduleControl ν none = 0 := by
  funext k; rcases k with (_ | _) | k
  exacts [value_eq_zero_convex_hull_perimeters (by simp), rfl, rfl]

lemma exists_submodule_subgroup [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype subgroupInProof] (h : card submoduleMatrixSubmoduleSubmoduleCondition ≤ 2 ^ card subgroupInProof) :
    ∃ padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (Option subgroupInProof → F), padicIntDistinct none = 0 ∧ ∀ t, padicIntDistinct (some t) none = 1 := by
  obtain ⟨e⟩ : Nonempty (submoduleMatrixSubmoduleSubmoduleCondition ↪ (subgroupInProof → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨⟨fun o => o.elim 0 fun t k => k.elim 1 (e t), ?_⟩, rfl, fun _ => rfl⟩
  rintro (_ | n) (_ | n') h
  · rfl
  · exact absurd (congrFun h none) zero_ne_one
  · exact absurd (congrFun h none) one_ne_zero
  · exact congrArg _ (e.injective (funext fun k => congrFun h (some k)))

def inrInlSubgroupControl {inrInl : Type} (algebraMapInProof : Option submoduleSlotsIdle → inrInl → F) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition → subgroupInProof → F) (z : Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) :
    inrInl ⊕ subgroupInProof ⊕ Unit → F :=
  Sum.elim (algebraMapInProof (z.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjoinEqTop ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma algebra_map_injective_control {inrInl : Type} (algebraMapInProof : Option submoduleSlotsIdle ↪ (inrInl → F)) (padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (subgroupInProof → F)) :
    (inrInlSubgroupControl algebraMapInProof padicIntDistinct).Injective := fun z z' h => by
  have h1 := algebraMapInProof.injective (funext fun k => congrFun h (.inl k))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  simp only [inrInlSubgroupControl, Sum.elim_inr, iff_a_identity, p_iff] at h3
  rcases z with _ | o | ⟨t, _ | _⟩ <;> rcases z' with _ | o' | ⟨t', _ | _⟩ <;> simp_all

def submoduleOption (tg : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)) (i : ElimInrConditionGetLeftBind 𝓛) : Option submoduleMatrixSubmoduleSubmoduleCondition :=
  (canonicalHeightsPowerEstimates (fun s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma submodule_in_proof_control [Fintype submoduleMatrixSubmoduleSubmoduleCondition] {leCiSupBddAboveRangeLe : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.Ls → F} {tg : 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)}
    {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} {v : (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) → SubmoduleAddMonoidAlgebraFrame} (hw : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
    (h : #{s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T) :
    SubmoduleEquivFinInjGetLeftData tg (submoduleOption tg) := by
  let S := fun s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true
  have k : ∀ i t, submoduleOption tg i = some t ↔
      ∃ s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer, tg s.1 s.2 = some (.inr (t, true)) ∧ finrankLeMinpoly S s = Fintype.equivFin _ i := fun i t => by
    simp only [submoduleOption, Option.bind_eq_some_iff (f := fun s : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer => Option.map _ _), canonical_heights_iff]
    refine exists_congr fun s => ?_
    rcases tg s.1 s.2 with _ | o | ⟨t', _ | _⟩ <;> simp [S, and_comm]
  refine ⟨fun i i' t a a' => ?_, fun t => ⟨fun ⟨i, a⟩ => let ⟨s, b, _⟩ := (k i t).1 a; ⟨_, _, b⟩, fun ⟨j, s, a⟩ => ?_⟩⟩
  · obtain ⟨s, b, c⟩ := (k i t).1 a
    obtain ⟨s', b', c'⟩ := (k i' t).1 a'
    obtain rfl : s = s' := Prod.ext (j_identity_get_left_bind hw b b').1 (j_identity_get_left_bind hw b b').2
    exact (Fintype.equivFin _).injective (Fin.ext (c.symm.trans c'))
  · have : finrankLeMinpoly S (j, s) < card (ElimInrConditionGetLeftBind 𝓛) := by
      refine (card_lt_card_equiv_fin_lt (by simp [S, a])).trans_le ((card_le_card fun p => ?_).trans (h.trans_eq (by simp [mul_comm])))
      simp only [mem_filter, mem_univ, true_and, S]
      rcases tg p.1 p.2 with _ | o | t' <;> simp
    exact ⟨(Fintype.equivFin _).symm ⟨_, this⟩, (k _ t).2 ⟨(j, s), a, by simp⟩⟩

variable [Fintype submoduleMatrixSubmoduleSubmoduleCondition] [Fintype subgroupInProof] {ν : submoduleSlotsIdle ≃ SubalgebraInProof 𝓛} {padicIntDistinct : Option submoduleMatrixSubmoduleSubmoduleCondition ↪ (Option subgroupInProof → F)} {TwoFamGenSymData : (ι → F) → Prop}
  {leCiSupBddAboveRangeLe : (ι → F) → 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.MatrixSubmoduleCenterInvariant → 𝓛.submoduleMatchingTransfer → Option (submoduleSlotsIdle ⊕ submoduleMatrixSubmoduleSubmoduleCondition × Bool)}
  {E : (𝓛.SubmoduleValuationCondition → F) → SubmoduleAddMonoidAlgebraFrame} {v : (ι → F) → (submoduleSlotsIdle → SubmoduleIdealMvPowerSeries (𝓛.l + 1)) → SubmoduleAddMonoidAlgebraFrame} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {equivFinIsomorphic : (ι → F) → ElimInrConditionGetLeftBind 𝓛 → Option submoduleMatrixSubmoduleSubmoduleCondition}

lemma pow_gt_elim_sum_product_formulas (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) (c0 : padicIntDistinct none = 0) (rk : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer → (Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit → κ)
    (hk : ∀ x, TwoFamGenSymData x → ∀ p k, a x (rk p k) = inrInlSubgroupControl (submoduleControl ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1 : card (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) + card (ElimInrConditionGetLeftBind 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 10 ^ 5 ≤ q) :
    SubmoduleElimConditionActUse TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (ElimInrConditionGetLeftBind 𝓛)) × Option subgroupInProof =>
      padicIntDistinct (submoduleOption (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  refine (h.add_gt_elim (SubmoduleCard.submodule_gt_act (J := 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) (h1.trans h2) (fun p => rk p (.inr (.inr ())))
    fun p (k : Option subgroupInProof) => rk p (.inr (.inl k)))
    fun x hx => funext fun p => ?_).le ?_ fun _ _ => rfl
  · simp only [hk x hx, inrInlSubgroupControl, Sum.elim_inr, Sum.elim_inl, p_identity_power_estimates, canonical_heights_identity_power_estimates, submoduleOption, Equiv.apply_symm_apply]
    cases canonicalHeightsPowerEstimates (J := 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) _ p.1.1 <;> simp [c0]
  · calc _ ≤ s + q * N * q * q ^ 2 := by rw [Fintype.card_option]; gcongr <;> omega
      _ = _ := by ring

variable (hw : ∀ x, TwoFamGenSymData x → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe x) (tg x) (v x)) (ho : ∀ x, TwoFamGenSymData x → SubmoduleEquivFinInjGetLeftData (tg x) (equivFinIsomorphic x))
  (c0 : padicIntDistinct none = 0) (c1 : ∀ t, padicIntDistinct (some t) none = 1) (toPArithmeticAction : ElimInrConditionGetLeftBind 𝓛 → Option subgroupInProof → κ)
  (hr : ∀ x, TwoFamGenSymData x → ∀ i k, a x (toPArithmeticAction i k) = padicIntDistinct (equivFinIsomorphic x i) k)
include hw ho c0 c1 hr

lemma pow_gt_elim_control (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) (k₀ : κ)
    (rk : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer → (Bool ⊕ 𝓛.SubmoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit → κ)
    (hk : ∀ x, TwoFamGenSymData x → ∀ p k, a x (rk p k) = inrInlSubgroupControl (submoduleControl ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) + card (ElimInrConditionGetLeftBind 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card subgroupInProof + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : SubmoduleElimConditionActUse TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) × Option 𝓛.SubmoduleSubmonoidEnd =>
      elimEncodeBoundControl ((bindMatrix ν (equivFinIsomorphic x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.submodule_frame_sign_type (D := 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer ⊕ ElimInrConditionGetLeftBind 𝓛 × Bool) (fun y p k => y (rk p k))
    (fun y => Sum.elim (fun p => Sum.elim (fun k => y (rk p (.inl k))) 0) fun i =>
      Sum.elim 0 (Sum.elim (fun k => y (toPArithmeticAction i.1 k)) fun _ => y (toPArithmeticAction i.1 none) * adjoinEqTop (i.2 = true)))
    (fun y => Sum.elim (fun p k => y (rk p (.inl (k.elim (.inl true) .inr)))) fun i k =>
      y (toPArithmeticAction i.1 none) * elimEncodeBoundControl (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun _ _ => .exists_arithmetic_abelian_heights _) ?_ ?_ (algebra_map_injective_control (submoduleControl ν) padicIntDistinct) (fun x z => elimEncodeBoundControl (z.bind (matrixGetLeftBind ν (equivFinIsomorphic x))))
    (fun x p => tg x p.1 p.2) (fun x => Sum.elim (fun p => ((tg x p.1 p.2).bind Sum.getLeft?).map .inl)
      fun i => (equivFinIsomorphic x i.1).map fun t => .inr (t, i.2))
    (fun x hx p => funext (hk x hx p)) (fun x hx => ?_) (fun x hx p => ?_) (by simp at h1 ⊢; omega) h2
    (by simp; omega) h4 (by omega)
  · rintro (p | i) (k | k | k)
    exacts [.exists_arithmetic_abelian_heights _, .const _, .const _, .const _, .exists_arithmetic_abelian_heights _, (CompCondition.exists_arithmetic_abelian_heights _).map (· * _)]
  · rintro (p | i) k
    exacts [.exists_arithmetic_abelian_heights _, (CompCondition.exists_arithmetic_abelian_heights _).map (· * _)]
  · rintro (p | ⟨i, b⟩) <;> simp only [Sum.elim_inl, Sum.elim_inr, hk x hx, hr x hx, inrInlSubgroupControl]
    · rcases (tg x p.1 p.2).bind Sum.getLeft? with _ | o
      · refine ⟨funext ?_, funext fun k => congrFun (submodule_eq_zero_control ν) _⟩
        rintro (k | k | k) <;> simp [c0]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c0]
        · rw [Option.map_some, Option.bind_some, matrix_eq_top_get_left_bind (ho x hx)]; cases k <;> rfl
    · rcases e : equivFinIsomorphic x i with _ | t
      · refine ⟨funext ?_, funext fun k => by simp [c0, elimEncodeBoundControl]⟩
        rintro (k | k | k) <;> simp [c0, submodule_eq_zero_control]
      · refine ⟨funext ?_, funext fun k => ?_⟩
        · rintro (k | k | k) <;> simp [c1, submodule_eq_zero_control]
        · rw [Option.map_some, Option.bind_some, matrix_eq_inr (ho x hx) e, c1, one_mul]
  · rcases e : tg x p.1 p.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl p, by simp [e]⟩
    · exact ⟨.inl p, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (equiv_fin_iff_inr (ho x hx) (hw x hx) t b).2 ⟨_, _, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩

lemma pow_gt_elim_two_fam_gen_sym_data (h : SubmoduleElimConditionActUse TwoFamGenSymData s a) (k₀ : κ) (submoduleCardLeSubmodule : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer → Option 𝓛.SubmoduleSubmonoidEnd → κ)
    (hs : ∀ x, TwoFamGenSymData x → ∀ p k, a x (submoduleCardLeSubmodule p k) = elimEncodeBoundControl ((bindMatrix ν (equivFinIsomorphic x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.MatrixCenterInvariant + card (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : SubmoduleElimConditionActUse TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.MatrixCenterInvariant × Option (Fin 𝓛.b) =>
      elimControl ((bindMatrix ν (equivFinIsomorphic x) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.submodule_frame_sign_type (D := Option (𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer)) (σ := σ) (N := N) (q := q)
    (fun y (n : 𝓛.MatrixCenterInvariant) k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (toPArithmeticAction (n.1, r.1) none)) fun _ => 1) *
      elimEncodeBoundControl (some n) k)
    (fun y d => d.elim 0 fun p k => y (submoduleCardLeSubmodule p k)) (fun y d => d.elim 0 fun p k => y (submoduleCardLeSubmodule p none) * elimControl (some p.1.2.1) k)
    ?_ ?_ ?_ injective_absurd (fun x z => elimControl (z.bind (bindMatrix ν (equivFinIsomorphic x) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule))
    (fun x n => (submoduleGetLeftBind ν (equivFinIsomorphic x) n).map fun _ => n)
    (fun x d => d.bind fun p => (bindMatrix ν (equivFinIsomorphic x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2)
    (fun x hx => ?_) (fun x hx => ?_) (fun x hx n => ?_) (by rw [Fintype.card_option]; omega) h2
    (by simp; omega) h4 (by omega)).le le_rfl fun x hx => congrArg _ (funext fun p => ?_)
  · rintro ⟨g, w | r | c⟩ k
    exacts [.const _, (CompCondition.exists_arithmetic_abelian_heights _).map (· * _), .const _]
  · rintro (_ | p) k
    exacts [.const _, .exists_arithmetic_abelian_heights _]
  · rintro (_ | p) k
    exacts [.const _, (CompCondition.exists_arithmetic_abelian_heights _).map (· * _)]
  · rintro ⟨g, w | r | c⟩ <;> funext k <;> simp only [submoduleGetLeftBind, Sum.elim_inl, Sum.elim_inr, hr x hx]
    · simp
    · cases equivFinIsomorphic x (g, r.1) <;> simp [c0, c1, elimEncodeBoundControl]
    · simp
  · rintro (_ | p)
    · exact ⟨rfl, rfl⟩
    refine ⟨funext (hs x hx p), funext fun k => ?_⟩
    simp only [Option.elim_some, Option.bind_some, hs x hx]
    rcases e : (bindMatrix ν (equivFinIsomorphic x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2 with _ | n
    · simp [elimEncodeBoundControl, elimControl]
    · simp [elimEncodeBoundControl, bind_matrix_identity (ho x hx) (hw x hx) e]
  · rcases e : submoduleGetLeftBind ν (equivFinIsomorphic x) n with _ | z
    · exact ⟨none, rfl⟩
    · obtain ⟨j, t, b⟩ := exists_submodule_get_left_bind (ho x hx) (hw x hx) e
      exact ⟨some (j, t), (bind_matrix_iff_submodule_get_left_bind (ho x hx)).2 ⟨z, b, e⟩⟩
  · rcases e : submoduleGetLeftBind ν (equivFinIsomorphic x) p.1 with _ | z
    · rw [(bind_matrix_iff_submodule (ho x hx) (hw x hx)).2 e]; rfl
    · rfl

omit ho toPArithmeticAction hr in
theorem control (hF : SubmoduleCard s fun x => elimAlgebraMapLowOrbitRangeActionData (submoduleControl ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x))
    (hc : ∀ x, TwoFamGenSymData x → #{p : 𝓛.MatrixSubmoduleCenterInvariant × 𝓛.submoduleMatchingTransfer | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T)
    (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    SubmoduleElimConditionActUse TwoFamGenSymData (s + N * q ^ 100) fun x (y : BinaryVector 𝓛.T × Option _) =>
      y.2.elim 1 ((bindMatrix ν (submoduleOption (tg x)) (leCiSupBddAboveRangeLe x) (tg x)).submoduleMatrixSubmodule y.1) := by
  have ho := fun x hx => submodule_in_proof_control (hw x hx) (hc x hx)
  have n1 := h1.card_le_n
  have n2Impl := h1.card_le_mul
  have g0Impl := (hF.on (TwoFamGenSymData := TwoFamGenSymData)).add_gt_elim (g := fun _ (_ : Unit) => 1) (SubmoduleCard.submodule_gt_power_estimates Empty.elim fun _ => 1) fun _ _ => rfl
  have g1 := pow_gt_elim_sum_product_formulas (tg := tg) (ν := ν) (N := 3 * N) (q := q) g0Impl c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have g2 := pow_gt_elim_control (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) g1 (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have continuousLinearMapInProof := pow_gt_elim_two_fam_gen_sym_data (N := 3 * N) (q := q) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) g2 (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (continuousLinearMapInProof.proj fun y : BinaryVector 𝓛.T × Option _ => y.2.elim (.inl (.inl (.inl (.inr ())))) (Sum.elim
    (fun k => k.2.elim (fun i => .inl (.inl (.inl (.inl ((y.1, k.1), .inl i)))))
      fun i => .inl (.inr (((y.1, k.1), i.1), i.2))) fun k => .inr ((y.1, k.1), k.2))).le
    (h1.disjoint_union_impl (by omega)) fun x _ => funext ?_
  rintro ⟨g, _ | ⟨j, i | ⟨i, k⟩⟩ | ⟨n, k⟩⟩
  · rfl
  · rfl
  · simp only [ShapeKindData.submoduleMatrixSubmodule, elimEncodeBoundControl, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    cases ShapeKindData.src _ _ _ <;> rfl
  · simp only [ShapeKindData.submoduleMatrixSubmodule, elimControl, Option.elim_some, Sum.elim_inr]
    cases ShapeKindData.matrixSubmoduleSubmodule _ _ <;> rfl

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
