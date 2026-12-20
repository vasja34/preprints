-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.AccTerm
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.StarCastGtConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section

abbrev DualNumber := Fin 3 ⊕ Bool
abbrev fail {matrixCenterInvariant : Type} : DualNumber ⊕ matrixCenterInvariant := .inl (.inr true)

variable {J z κ : ℕ} {Bl matrixCenterInvariant : Type} [Fintype Bl] [Fintype matrixCenterInvariant]

def MaximalIdealMembership (st : BsImpl J z) (f : DualNumber) : Prop :=
  f.elim (fun c => ∃ k, st = .inr (some (c, k))) fun b => cond b (∀ j, st ≠ .inl j) (st = .inr none)
def encardLeB (nm : BsImpl J z ↪ (matrixCenterInvariant → F)) (st : BsImpl J z) : DualNumber ⊕ matrixCenterInvariant → F := Sum.elim (fun f => adjoinEqTop (MaximalIdealMembership st f)) (nm st)

lemma encard_bound (nm : BsImpl J z ↪ (matrixCenterInvariant → F)) : (encardLeB nm).Injective := fun a b h =>
  nm.injective (funext fun i => congrFun h (.inr i))
lemma inl_iff_cond_fail (nm : BsImpl J z ↪ (matrixCenterInvariant → F)) (st : BsImpl J z) (f : DualNumber) : encardLeB nm st (.inl f) = 1 ↔ MaximalIdealMembership st f :=
  @p_iff Val.aevalEqZeroSValid _

def dist_bound_power_estimates (c : Bl → DualNumber ⊕ matrixCenterInvariant → F) (f : DualNumber) : ℕ := #{b | c b (.inl f) = 1}
def elimCondEqualityGadgets (κ m : ℕ) (s : ThreeSymbols) (f : DualNumber) : ℕ :=
  s.elim 0 fun c => cond c (f.elim ![0, κ + 1, 0] 0) (f.elim ![κ + 1, 0, 0] fun b => cond b m 0)
def elimCondCondFail (κ m : ℕ) (s : ThreeSymbols) (f : DualNumber) : ℕ :=
  s.elim (f.elim ![κ, κ, 0] fun b => cond b (2 * κ) 0) fun c =>
    cond c (f.elim ![κ, m, 0] fun b => cond b m 0) (f.elim ![m, 0, m] fun _ => m)
def ElimCondCardCondition (κ : ℕ) (s : ThreeSymbols) (c : Bl → DualNumber ⊕ matrixCenterInvariant → F) : Prop :=
  ∀ f, elimCondEqualityGadgets κ (card Bl) s f ≤ dist_bound_power_estimates c f ∧ dist_bound_power_estimates c f ≤ elimCondCondFail κ (card Bl) s f

lemma ElimCondCardCondition.fail_le_mul {c : Bl → DualNumber ⊕ matrixCenterInvariant → F} (h : ElimCondCardCondition κ none c) : #{b | c b fail = 1} ≤ 2 * κ := (h (.inr true)).2

lemma dist_bound_le_card (c : Bl → DualNumber ⊕ matrixCenterInvariant → F) (f : DualNumber) : dist_bound_power_estimates c f ≤ card Bl := card_le_univ _

lemma iff_dist_bound_inl (nm : BsImpl J z ↪ (matrixCenterInvariant → F)) (s : ThreeSymbols) (st : Bl → BsImpl J z) :
    ElimCondCardCondition κ s (fun b => encardLeB nm (st b)) ↔ CharZeroConditionAccTerm κ s st := by
  have e1 : ∀ c, dist_bound_power_estimates (fun b => encardLeB nm (st b)) (.inl c) = mulEqZero st c := fun c => by
    simp only [dist_bound_power_estimates, mulEqZero, inl_iff_cond_fail]; convert rfl; rfl
  have e2 : dist_bound_power_estimates (fun b => encardLeB nm (st b)) (.inr false) ≤ 0 ↔ ∀ b, st b ≠ .inr none := by
    simp [dist_bound_power_estimates, inl_iff_cond_fail, MaximalIdealMembership]
  have e3Impl : card Bl ≤ dist_bound_power_estimates (fun b => encardLeB nm (st b)) (.inr true) ↔ ∀ b j, st b ≠ .inl j := by
    rw [(dist_bound_le_card _ _).ge_iff_eq, dist_bound_power_estimates, ← card_univ, card_filter_eq_iff]
    simp [inl_iff_cond_fail, MaximalIdealMembership]
  have e4 : (∀ b, st b ≠ .inr none) → mulEqZero st 2 = 0 →
      dist_bound_power_estimates (fun b => encardLeB nm (st b)) (.inr true) ≤ mulEqZero st 0 + mulEqZero st 1 := fun h h2 => by
    refine (card_le_card fun b hb => ?_).trans (card_union_le _ _)
    simp only [mulEqZero, card_eq_zero, filter_eq_empty_iff, mem_univ, true_imp_iff, not_exists] at h2
    simp only [inl_iff_cond_fail, mem_filter, mem_univ, true_and, MaximalIdealMembership, Sum.elim_inr, cond, mem_union] at hb ⊢
    rcases e : st b with j | _ | ⟨c, k⟩
    · exact absurd e (hb j)
    · exact absurd e (h b)
    · fin_cases c
      exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩, absurd e (h2 k)]
  have l := dist_bound_le_card fun b => encardLeB nm (st b)
  have analyticAtInProof := l (.inl 0); have l1 := l (.inl 1); have l2_impl := l (.inl 2)
  have exp_le_norm := l (.inr true); have log_le_mul := l (.inr false)
  rw [e1] at analyticAtInProof l1 l2_impl
  rcases s with _ | _ | _ <;>
    simp only [ElimCondCardCondition, CharZeroConditionAccTerm, elimCondEqualityGadgets, elimCondCondFail, Sum.forall, Bool.forall_bool, Fin.forall_fin_succ, Option.elim, cond,
      Sum.elim_inl, Sum.elim_inr, e1, e2, e3Impl, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
      IsEmpty.forall_iff, zero_le, true_and, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  · refine ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, ?_⟩⟩
    have := e4 h.1 h.2.1
    omega
  · exact ⟨fun h => ⟨h.2.2.1, by omega⟩, fun h => ⟨by omega, log_le_mul, h.1, exp_le_norm⟩⟩
  · exact ⟨fun h => ⟨h.2.1, by omega⟩, fun h => ⟨by omega, h.1, exp_le_norm⟩⟩

lemma matrix_in_proof_cond_fail (nm : BsImpl J z ↪ (matrixCenterInvariant → F)) (s : ThreeSymbols) (T : Bl → (DualNumber ⊕ matrixCenterInvariant → F) → SubmoduleAddMonoidAlgebraFrame)
    (hT : ∀ b c, (¬ ∃ st, encardLeB nm st = c) → T b c = 0) :
    ∑ c : Bl → DualNumber ⊕ matrixCenterInvariant → F, adjoinEqTop (ElimCondCardCondition κ s c) * ∏ b, T b (c b) =
      ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroConditionAccTerm κ s st) * ∏ b, T b (encardLeB nm (st b)) := by
  refine (Fintype.sum_of_injective (fun (st : Bl → BsImpl J z) b => encardLeB nm (st b))
    (fun a b h => funext fun i => encard_bound nm (congrFun h i)) _ _ (fun c hc => ?_) fun st => ?_).symm
  · by_contra hNeInProof
    have : ∀ b, ∃ st, encardLeB nm st = c b := fun b => by
      by_contra h
      exact hNeInProof (by rw [prod_eq_zero (mem_univ b) (hT b _ h), mul_zero])
    choose st hst using this
    exact hc ⟨st, funext hst⟩
  · rw [propext_exacts_eq (iff_dist_bound_inl nm s st)]

variable [Val] {ι : Type} [Nonempty ι]

lemma submodule_gt_act_cond_fail {w : ℕ} {act : (ι → F) → Bl → F} (ha : ∀ j, CompCondition (act · j)) (hw : card Bl < 2 ^ (w + 1))
    (lo hi : ℕ) : HasSubmoduleBound (40 * (card Bl + 1) * (w + 1)) fun x =>
      adjoinEqTop (lo ≤ #{b | act x b = 1} ∧ #{b | act x b = 1} ≤ hi) := by
  by_cases hlo : lo ≤ card Bl
  · refine (submodule_gt_host (submodule_gt_add_bound_sum_fin_eq_sum_range_extend_injective (n := card Bl - lo) (fun j => (ha j).map (· + 1)) hw (by omega))
      (submodule_gt_add_bound_sum_fin_eq_sum_range_extend_injective (n := min hi (card Bl)) ha hw (by omega))).mono (le_of_eq (by ring)) fun x => propext_exacts_eq ?_
    have h1 := card_filter_add_card_filter_not (s := univ) fun b => act x b = 1
    have h2 : #{b | act x b + 1 = 1} = #{b | ¬ act x b = 1} := by
      congr 1; ext b; rcases a_identity_sparse_compaction (act x b) with h | h <;> simp [h]
    have h3 : ∀ a : Bl → F, add_bound_sum_product_formulas (a · = 1) (card Bl) = #{b | a b = 1} := fun a => by rw [add_bound_identity]; convert rfl
    rw [h3, h3, h2]
    rw [card_univ] at h1
    omega
  · refine (submodule_gt_arg_comp (CompCondition.const 0) (CompCondition.const 0) (CompCondition.const 0) fun _ _ _ => False).mono
      (Nat.mul_pos (by omega) (by omega)) fun x => propext_exacts_eq ⟨False.elim, fun h => ?_⟩
    exact hlo (h.1.trans (card_le_univ _))

lemma submodule_gt_cond_fail {w : ℕ} {c : (ι → F) → Bl → DualNumber ⊕ matrixCenterInvariant → F} (hc : ∀ j k, CompCondition (c · j k)) (hw : card Bl < 2 ^ (w + 1))
    (s : ThreeSymbols) : HasSubmoduleBound (200 * (card Bl + 1) * (w + 1)) fun x => adjoinEqTop (ElimCondCardCondition κ s (c x)) :=
  submodule_in_proof_arg_comp (submodule_gt fun f : DualNumber => submodule_gt_act_cond_fail (fun j => hc j (.inl f)) hw _ _) (le_of_eq (by simp; ring))

omit [Val] [Nonempty ι] in
lemma submodule_gt_mono {T A : Type} [Fintype T] [Fintype A] [Nonempty T] [Nonempty A] (ψ : T → (A → F) → SignType × ℤ) {a : ℕ}
    (ha : card T + card A ≤ a) : ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, ∃ t u, φ v = ψ t u) ∧
      ∀ (V : Val) (j : ℕ), V.SrcCompatAevalIffTgtData j φ → ∀ t, HasSubmoduleBound 1 fun u => mono j (ψ t u) := by
  obtain ⟨e⟩ : Nonempty (T ⊕ A ↪ Fin a) := Function.Embedding.nonempty_of_card_le (by simpa using ha)
  let selImpl : T → T → F := fun t => Pi.single t 1
  have hs : selImpl.Injective := fun t t' h => by
    by_contra hNeInProof
    simpa [selImpl, hNeInProof] using congrFun h t
  let ψ' : (T ⊕ A → F) → SignType × ℤ := fun v => ψ (Function.invFun selImpl fun t => v (.inl t)) fun k => v (.inr k)
  refine ⟨fun v => ψ' fun k => v (e k), fun v => ⟨_, _, rfl⟩, fun V j ⟨t₀, e', h1, h2⟩ t => ?_⟩
  have hV : V.SrcCompatAevalIffTgtData j ψ' := ⟨t₀, e.trans e', h1, h2⟩
  refine submodule_in_proof_const (HasSubmoduleBound.matrix_eq_aeval hV (g := fun u => Sum.elim (selImpl t) u) ?_) fun u => ?_
  · rintro (k | k); exacts [CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _]
  · simp only [ψ', Sum.elim_inl, Sum.elim_inr]
    rw [Function.leftInverse_invFun hs t]

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
