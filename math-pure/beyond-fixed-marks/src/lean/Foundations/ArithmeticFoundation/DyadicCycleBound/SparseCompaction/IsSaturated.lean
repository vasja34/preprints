-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SparseCompaction.SumFinEqSumRangeExtendInjective
public import ArithmeticFoundation.DyadicCycleBound.SumProductFormulas.NormFlags

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)


noncomputable section
attribute [local instance] Val.aevalEqZeroSValid
structure IntermediateFieldBaseSubmoduleSum (l : ℕ) where
  intermediateFieldFinInf : Type
  NumberFieldFinrankConditionVal : intermediateFieldFinInf → Type
  [i1_impl : Fintype intermediateFieldFinInf] [i2_impl : ∀ k, Fintype (NumberFieldFinrankConditionVal k)]
  base : ∀ k, (NumberFieldFinrankConditionVal k → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame
attribute [instance] IntermediateFieldBaseSubmoduleSum.i1_impl IntermediateFieldBaseSubmoduleSum.i2_impl
def IntermediateFieldBaseSubmoduleSum.RelativeInequalityAt {l} (𝓜 : IntermediateFieldBaseSubmoduleSum l) (Λ : Type) (f : (Λ → SubmoduleIdealMvPowerSeries l) → SubmoduleAddMonoidAlgebraFrame) : Prop :=
  ∃ (k : 𝓜.intermediateFieldFinInf) (arg : 𝓜.NumberFieldFinrankConditionVal k → Option Λ) (sh : 𝓜.NumberFieldFinrankConditionVal k → BinaryVector l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def DecCardCondition {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ SubmoduleCard S μ
def IsSaturatedImpl {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace LevelReduction
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def IdealMvPowerSeries (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ SubmoduleCard S μ
lemma IdealMvPowerSeries.mono (h : IdealMvPowerSeries M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : IdealMvPowerSeries M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, submodule_in_proof_arg_comp c h2⟩
lemma IdealMvPowerSeries.map (h : IdealMvPowerSeries M S ν) (g : N → α) : IdealMvPowerSeries M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma IdealMvPowerSeries.comp (h : IdealMvPowerSeries M S ν) (r : R → R') : IdealMvPowerSeries M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, submodule_gt_ring c (Sum.map r id)⟩
lemma IdealMvPowerSeries.const (n : N) : IdealMvPowerSeries 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    submodule_in_proof_const one_gt fun _ => by simp [funext_iff]⟩
lemma IdealMvPowerSeries.product_submodules [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, IdealMvPowerSeries M S (ν i)) :
    IdealMvPowerSeries (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, submodule_in_proof_const (submodule_gt fun i => submodule_gt_ring (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma IdealMvPowerSeries.eval_eq_zero {ν' : (R → F) → α} (h : IdealMvPowerSeries M S ν) (h' : IdealMvPowerSeries M' S' ν') :
    IdealMvPowerSeries (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    submodule_in_proof_const (submodule_gt_host (submodule_gt_ring c (Sum.map id .inl)) (submodule_gt_ring c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma IdealMvPowerSeries.mpr_in_proof [Fintype ι] (h : IdealMvPowerSeries M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    IdealMvPowerSeries (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => valuationLeOne _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), normedFieldEqNorm, by simp,
    fun ω => (k_identity (hw _ _)).symm, ?_⟩
  have k := SubmoduleCard.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (submodule_gt_ring c (Sum.map Sum.inl id))
    (submodule_gt_sparse_compaction (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => normedFieldEqNorm (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (submodule_gt fun j => submodule_card_sum_fin_eq_sum_range_extend_injective (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [CompCondition.const _, CompCondition.exists_arithmetic_abelian_heights _]
          · exact CompCondition.exists_arithmetic_abelian_heights _)
        fun u => adjoinEqTop (normedFieldEqNorm (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (submodule_gt_sum (fun _ _ => CompCondition.exists_arithmetic_abelian_heights _) fun _ => CompCondition.exists_arithmetic_abelian_heights _))
  refine submodule_in_proof_const (submodule_in_proof_arg_comp k ?_) fun x => propext_exacts_eq ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ k_identity (hw _ _), a_identity_sum_fin_eq_sum_range_extend_injective⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : RealDepData (Fin z) z}
lemma pow_bound_le (h : c ≤ c') : Γ.logHeightLeFinrankPreLam c ≤ Γ.logHeightLeFinrankPreLam c' := range_polynomial_identity_le h
lemma monomial_le_k (n) : n * Γ.logHeightLeFinrankPreLam c ≤ Γ.logHeightLeFinrankPreLam (n + c) := mul_le_add_enc_le_add_left n
lemma add_bound_is_saturated {a b} (h : a ≤ Γ.logHeightLeFinrankPreLam c) (h' : b ≤ Γ.logHeightLeFinrankPreLam c') : a + b ≤ Γ.logHeightLeFinrankPreLam (2 + (c + c')) := add_bound_enc_le_add_left h h'
lemma pow_bound_in_proof_is_saturated : z ^ c ≤ Γ.logHeightLeFinrankPreLam c := pow_bound_in_proof_enc_le_add_left
def MonoCondition (Γ : RealDepData (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := IdealMvPowerSeries (z ^ (c + 2)) (Γ.logHeightLeFinrankPreLam c) ν
def SubringAlgebraicNumbers (Γ : RealDepData (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := IdealMvPowerSeries (Γ.logHeightLeFinrankPreLam c) (Γ.logHeightLeFinrankPreLam c) ν
lemma MonoCondition.mono (h : MonoCondition Γ c ν) (hc : c ≤ c') : MonoCondition Γ c' ν := IdealMvPowerSeries.mono h (pow_bound_in_proof_inst_fintype_priority (by omega)) (pow_bound_le hc)
lemma SubringAlgebraicNumbers.mono (h : SubringAlgebraicNumbers Γ c ν) (hc : c ≤ c') : SubringAlgebraicNumbers Γ c' ν := IdealMvPowerSeries.mono h (pow_bound_le hc) (pow_bound_le hc)
lemma MonoCondition.option_equiv_left_eq_polynomial (h : MonoCondition Γ c ν) : SubringAlgebraicNumbers Γ (c + 2) ν := IdealMvPowerSeries.mono h pow_bound_in_proof_is_saturated (pow_bound_le (by omega))
lemma SubringAlgebraicNumbers.up (h : SubringAlgebraicNumbers Γ c ν) : SubringAlgebraicNumbers (Γ.up c) 0 ν :=
  IdealMvPowerSeries.mono h (by simp [RealDepData.up, RealDepData.logHeightLeFinrankPreLam]) (by simp [RealDepData.up, RealDepData.logHeightLeFinrankPreLam])
lemma MonoCondition.map (h : MonoCondition Γ c ν) (g : N → α) : MonoCondition Γ c fun ω => g (ν ω) := IdealMvPowerSeries.map h g
lemma MonoCondition.congr (h : MonoCondition Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : MonoCondition Γ c ν' := by rwa [funext e]
lemma MonoCondition.comp (h : MonoCondition Γ c ν) (r : R → R') : MonoCondition Γ c fun ω => ν fun i => ω (r i) := IdealMvPowerSeries.comp h r
lemma MonoCondition.const (n : N) : MonoCondition Γ c fun _ : R → F => n := (IdealMvPowerSeries.const n).mono (pow_bound_in_proof_inst_fintype_priority (c := 0) zero_le) zero_le
lemma MonoCondition.product_submodules [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, MonoCondition Γ c (ν i)) :
    MonoCondition Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (IdealMvPowerSeries.product_submodules h).mono (by rw [← pow_mul]; exact pow_bound_in_proof_inst_fintype_priority (by nlinarith)) ((monomial_le_k _).trans (pow_bound_le (by nlinarith)))
lemma MonoCondition.eval_eq_zero {ν' : (R → F) → α} (h : MonoCondition Γ c ν) (h' : MonoCondition Γ c' ν') :
    MonoCondition Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (IdealMvPowerSeries.eval_eq_zero h h').mono ((cast_matrix_inst_fintype_priority le_rfl le_rfl).trans (pow_bound_in_proof_inst_fintype_priority (by omega))) (add_bound_is_saturated le_rfl le_rfl)
lemma MonoCondition.sum' [Fintype ι] (h : MonoCondition Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : SubringIsomorphic z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    IdealMvPowerSeries (2 * m) (Γ.logHeightLeFinrankPreLam (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (IdealMvPowerSeries.mpr_in_proof h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((add_bound_is_saturated le_rfl ((cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority 400)
    (add_le_pow_inst_fintype_priority hι (pow_bound_in_proof_inst_fintype_priority (c := 0) le_rfl))) le_rfl) (k.trans (cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority 2) hm))).trans pow_bound_in_proof_is_saturated)).trans (pow_bound_le (by omega)))
lemma MonoCondition.log_le_finrank [Fintype ι] (h : MonoCondition Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : SubringIsomorphic z c' ι) :
    MonoCondition Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (pow_bound_in_proof_inst_fintype_priority (c := 0) zero_le)).mono
    ((cast_matrix_inst_fintype_priority (a_le_pow_inst_fintype_priority 2) le_rfl).trans (pow_bound_in_proof_inst_fintype_priority (by omega))) le_rfl
lemma MonoCondition.sub_is_saturated (r : R) : MonoCondition Γ 412 fun ω => ω r :=
  (((MonoCondition.const (c := 0) ()).log_le_finrank (fun _ : Unit => r) (fun _ _ t => t = 1) (SubringIsomorphic.coeff_eq_support _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma MonoCondition.up {n : (R → F) → ℕ} (h : MonoCondition Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    MonoCondition (Γ.up c') 0 n := by
  have := hz.out
  refine MonoCondition.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (SubringIsomorphic.coeff_eq_support _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((pow_bound_le hc).trans (by simp [RealDepData.up, RealDepData.logHeightLeFinrankPreLam]))) (by simp [hn])
lemma SubringAlgebraicNumbers.computable_gt_is_saturated {p : (R → F) → Prop} (h : SubringAlgebraicNumbers Γ c ν) (hp : MonoCondition Γ c' p) (g : N → α) (d : α) :
    SubringAlgebraicNumbers Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (SubringIsomorphic.coeff_eq_support _) (m := 1)
    (pow_bound_in_proof_inst_fintype_priority (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).eval_eq_zero h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((monomial_le_k 2).trans (pow_bound_le (by omega : _ ≤ c + 2 * c' + 414)))
    ((add_bound_is_saturated le_rfl le_rfl).trans (pow_bound_le (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [SubringAlgebraicNumbers] using this

end LevelReduction
end
end ArithmeticProofFramework.DyadicCycleBound
