-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ExistsContContinuous
public import ArithmeticFoundation.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace ArithmeticProofFramework


def MixedAlphabetIndex.pairIndicatorIdentity (n : MixedAlphabetIndex) (j : ℕ) : BinaryIndex := Nat.pair (Nat.pair n.1 n.2) j
def MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.pairIndicatorIdentity j) : ℕ) * 2 ^ (k - 1 - j)

namespace ClassDefReducibilityWarnTheory
def equivArrowCongr (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem indicator_identity_identity_approx_div_le_div_right (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) :
    MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n = equivArrowCongr k fun j => ω (n.pairIndicatorIdentity j) := by
  rw [MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type, equivArrowCongr, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem indicator_identity_lt_pow (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) : MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n < 2 ^ k := by
  rw [indicator_identity_identity_approx_div_le_div_right]; exact Fin.is_lt _
end ClassDefReducibilityWarnTheory

theorem MixedAlphabetIndex.size_strict_bound (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) :
    CoordinateAlphabet.size n * MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n / 2 ^ k < CoordinateAlphabet.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (ClassDefReducibilityWarnTheory.indicator_identity_lt_pow k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def MixedAlphabetIndex.approx (k : ℕ) (ω : SampleSpace BinaryIndex) : SampleSpace MixedAlphabetIndex := fun n => ⟨_, MixedAlphabetIndex.size_strict_bound k ω n⟩
def MixedAlphabetIndex.submodule_card_power_estimates (k : ℕ) (I : Finset MixedAlphabetIndex) : Finset BinaryIndex := I.biUnion fun n => (Finset.range k).image n.pairIndicatorIdentity
def PartitionPath.pull (k : ℕ) (x : PartitionPath MixedAlphabetIndex) : PartitionPath BinaryIndex :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (MixedAlphabetIndex.approx k) (x t)

namespace ClassDefReducibilityWarnTheory
open ContinuousDifferentiableCondition
variable {I I' : Finset MixedAlphabetIndex} {J : Finset BinaryIndex} {k k' : ℕ}

theorem n_identity_approx_div_le_div_right {n n' : MixedAlphabetIndex} {j j' : ℕ} (h : n.pairIndicatorIdentity j = n'.pairIndicatorIdentity j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem submodule_card_iff {b : BinaryIndex} : b ∈ MixedAlphabetIndex.submodule_card_power_estimates k I ↔ ∃ n ∈ I, ∃ j < k, n.pairIndicatorIdentity j = b := by
  simp [MixedAlphabetIndex.submodule_card_power_estimates]

theorem submodule_card_inclusion (hk : k ≤ k') (hI : I ⊆ I') : MixedAlphabetIndex.submodule_card_power_estimates k I ⊆ MixedAlphabetIndex.submodule_card_power_estimates k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := submodule_card_iff.1 hb
  submodule_card_iff.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem valuation_bound_le_setoid (hJImpl : MixedAlphabetIndex.submodule_card_power_estimates k I ⊆ J) : coordinatePartition J ≤ Setoid.comap (MixedAlphabetIndex.approx k) (coordinatePartition I) := by
  intro ω ω' e
  refine ElimCondition.valuation_bound_iff.2 fun n hn => Fin.ext ?_
  have : MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n = MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [ElimCondition.valuation_bound_iff.1 e _ (hJImpl (submodule_card_iff.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [MixedAlphabetIndex.approx, this]

def sizeApproxDivLeDivRight {N : Type} [CoordinateAlphabet N] [DecidableEq N] (J : Finset N) (p : SampleSpace N → Prop) : ℝ :=
  degreeOfEqMinpoly fun a : (n : J) → Fin (CoordinateAlphabet.size (n : N)) => p (extendByZero J a)

theorem size_eq_prod (hJImpl : MixedAlphabetIndex.submodule_card_power_estimates k I ⊆ J) (p : MixedAlphabetIndex → ℕ → Prop) :
    sizeApproxDivLeDivRight J (fun ω => ∀ n ∈ I, p n (MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n)) = ∏ n ∈ I, degreeOfEqMinpoly fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : MixedAlphabetIndex).pairIndicatorIdentity j ∈ J := fun n j => hJImpl (submodule_card_iff.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := n_identity_approx_div_le_div_right (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (inl_identity_card_congr_gt (equivArrowCongr k) fun d => p n d).symm]
  rw [← prod_identity_exists_cont_continuous, ← fib_inl_identity_gt f surj]
  refine propext_submodule_eq fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [indicator_identity_identity_approx_div_le_div_right]
  have : (fun j : Fin k => extendByZero J a ((n : MixedAlphabetIndex).pairIndicatorIdentity j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem mul_eq_add_approx_div_le_div_right {q m c : ℕ} (hm : 0 < m) (hc : c < q) : degreeOfEqMinpoly (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [inl_identity_exists_cont_continuous, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_eq_at_top {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => degreeOfEqMinpoly fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => mul_eq_add_approx_div_le_div_right (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_size (I : Finset MixedAlphabetIndex) (dimSelfSumOfIsEmpty : SampleSpace MixedAlphabetIndex) :
    Tendsto (fun k => sizeApproxDivLeDivRight (MixedAlphabetIndex.submodule_card_power_estimates k I) fun ω => coordinatePartition I (MixedAlphabetIndex.approx k ω) dimSelfSumOfIsEmpty) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))))) := by
  have : ∀ k, (sizeApproxDivLeDivRight (MixedAlphabetIndex.submodule_card_power_estimates k I) fun ω => coordinatePartition I (MixedAlphabetIndex.approx k ω) dimSelfSumOfIsEmpty) =
      ∏ n ∈ I, degreeOfEqMinpoly fun d : Fin (2 ^ k) => CoordinateAlphabet.size n * d / 2 ^ k = dimSelfSumOfIsEmpty n := fun k => by
    rw [← size_eq_prod subset_rfl fun n d => CoordinateAlphabet.size n * d / 2 ^ k = dimSelfSumOfIsEmpty n]
    exact propext_submodule_eq fun a => ElimCondition.valuation_bound_iff.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_eq_at_top (dimSelfSumOfIsEmpty n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem indicator_identity_identity_step_rank_integrals (k : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) :
    MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type (k + 1) ω n = 2 * MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n + ω (n.pairIndicatorIdentity k) := by
  rw [MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type, Finset.sum_range_succ, MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem indicator_identity_bound_approx_div_le_div_right (k i : ℕ) (ω : SampleSpace BinaryIndex) (n : MixedAlphabetIndex) : MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n * 2 ^ i ≤ MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type (k + i) ω n ∧
    MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type (k + i) ω n < (MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.pairIndicatorIdentity (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, indicator_identity_identity_step_rank_integrals, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem range_bound_approx_div_le_div_right {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem size_bound_step_rank_integrals (hk : k ≤ k') {n : MixedAlphabetIndex} (hJImpl : MixedAlphabetIndex.submodule_card_power_estimates k {n} ⊆ J) :
    sizeApproxDivLeDivRight J (fun ω => MixedAlphabetIndex.approx k ω n ≠ MixedAlphabetIndex.approx k' ω n) ≤ CoordinateAlphabet.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => CoordinateAlphabet.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = CoordinateAlphabet.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc sizeApproxDivLeDivRight J (fun ω => MixedAlphabetIndex.approx k ω n ≠ MixedAlphabetIndex.approx (k + i) ω n)
      ≤ sizeApproxDivLeDivRight J fun ω => ∀ n' ∈ ({n} : Finset MixedAlphabetIndex), f (MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n') ≠ f (MixedAlphabetIndex.indicator_identity_add_monoid_algebra_sign_type k ω n' + 1) := by
        refine measure_real_mono_submodule_le fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := indicator_identity_bound_approx_div_le_div_right k i (extendByZero J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = degreeOfEqMinpoly fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [size_eq_prod hJImpl fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ CoordinateAlphabet.size n / 2 ^ k := by
        have := range_bound_approx_div_le_div_right mono (2 ^ k)
        rw [show f (2 ^ k) = CoordinateAlphabet.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [inl_identity_exists_cont_continuous, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem size_bound_approx_div_le_div_right (hk : k ≤ k') (hJImpl : MixedAlphabetIndex.submodule_card_power_estimates k I ⊆ J) :
    sizeApproxDivLeDivRight J (fun ω => ¬ coordinatePartition I (MixedAlphabetIndex.approx k ω) (MixedAlphabetIndex.approx k' ω)) ≤ (∑ n ∈ I, CoordinateAlphabet.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (measure_real_mono_submodule_le fun a h => ?_) ((sum_bound_exists_cont_continuous I fun n a =>
    MixedAlphabetIndex.approx k (extendByZero J a) n ≠ MixedAlphabetIndex.approx k' (extendByZero J a) n).trans (Finset.sum_le_sum fun n hn =>
      size_bound_step_rank_integrals hk ((submodule_card_inclusion le_rfl (Finset.singleton_subset_iff.2 hn)).trans hJImpl)))
  simpa [ElimCondition.valuation_bound_iff] using h

end ClassDefReducibilityWarnTheory
end ArithmeticProofFramework
