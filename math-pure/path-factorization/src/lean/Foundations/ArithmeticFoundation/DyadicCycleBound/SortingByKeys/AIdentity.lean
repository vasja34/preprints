-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.SubmoduleSystem

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {ι X J : Type} [Fintype X] [Fintype J]

def aIdentity (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma a_identity_le_card (f : X → ℕ) (x : X) : aIdentity f x ≤ card X := card_le_univ _

lemma a_identity_identity {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : aIdentity f x = q x := by
  rw [aIdentity, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]

lemma strict_mono_gt_a_identity {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩

lemma lex_strict_bound {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

omit [Fintype X] in
lemma injective_gt_add_a_identity {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := fun x y h => by
  have a := lex_strict_bound (a := k x) (b := k y) (hW x) (hW y)
  have b := lex_strict_bound (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)

lemma card_gt_a_identity {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, CompCondition (k · z i))
    (hp : ∀ z i, CompCondition (p · z i)) : SubmoduleValCondition (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      adjoinEqTop (∀ z, normedFieldEqNorm (p x z) = aIdentity (fun z => normedFieldEqNorm (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact submodule_in_proof_const one_gt fun x => by simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => strict_mono_gt_a_identity (injective_gt_add_a_identity (k := fun z => normedFieldEqNorm (k x z)) he hw) hn
  have v : ∀ t, CompCondition fun x : ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => CompCondition.exists_arithmetic_abelian_heights _
  have finsuppStrictBound : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : Nonempty (ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, finsuppStrictBound⟩)⟩
  let val : (ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (valuationLeOne w (e z))
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host
    (submodule_gt fun z => DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (fun i => (hp z i).support_eq_algebra_map Sum.inl) (fun i => .const (valuationLeOne w (n + 1) i)) (.const 0)
      (.const 1))
    (submodule_gt fun i : Fin n => HasSubmoduleBound.x_le_exp_arg_comp (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (cons_mv_polynomial _ (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => valuationLeOne w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).support_eq_algebra_map Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).support_eq_algebra_map Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a : (n + 1) * (h + 2 * w + 1) * 1 ≤ (n + 1) * (h + 2 * w + 1) * (w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w)]
  have hKIdentityIdentity : ∀ i : Fin (n + 1), normedFieldEqNorm (valuationLeOne w i) = i := fun i => k_identity (by omega)
  have psImpl : ∀ q' : X ≃ Fin (n + 1), (StrictMono fun i => normedFieldEqNorm (k x (q'.symm i)) * 2 ^ w + e (q'.symm i)) →
      ∀ z, aIdentity (fun z => normedFieldEqNorm (k x z) * 2 ^ w + e z) z = q' z := fun q' a z => a_identity_identity q' a z
  have idealAIdentity : ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← k_identity (hw z), ← k_identity (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    k_identity (show n + 1 < 2 ^ w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA : ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (a_identity_sum_fin_eq_sum_range_extend_injective rfl)
    let q' : X ≃ Fin (n + 1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => idealAIdentity z z' (by rw [hA, hA, show (⟨_, h1 z⟩ : Fin _) = _ from a]), by simp [hn]⟩)
    have hA' : ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono : StrictMono fun i => normedFieldEqNorm (k x (q'.symm i)) * 2 ^ w + e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, k_identity (hw _)] using h2 i
    have qq : q' = q x := Equiv.ext fun z => Fin.ext ((psImpl q' mono z).symm.trans (psImpl _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (psImpl _ mono z).symm⟩
  · subst h1
    simp only [psImpl _ (hq x)] at h2
    have hp' : ∀ z, p x z = valuationLeOne w (q x z) := fun z => a_identity_sum_fin_eq_sum_range_extend_injective (h2 z)
    have inj : ∀ i j : Fin (n + 1), valuationLeOne w i = valuationLeOne w j → i = j := fun i j a => Fin.ext (by rw [← hKIdentityIdentity, a, hKIdentityIdentity])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, k_identity (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]

lemma algebra_map_identity_a_identity (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, aIdentity (fun z => k z.1 * W + e z) x / 2 = aIdentity (fun z => k z.1 * W + e z) y / 2 ∧
      aIdentity (fun z => k z.1 * W + e z) x % 2 ≠ aIdentity (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := strict_mono_gt_a_identity (injective_gt_add_a_identity (k := fun z => k z.1) he hW) (m := card J * 2) (by simp)
  have lt : ∀ x y, (q x : ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← lex_strict_bound (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even : ∀ x y, (q y : ℕ) = q x + 1 → (q x : ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have : aIdentity (fun z => k z.1 * W + e z) y = #(({j | k j ≤ k x.1} : Finset J) ×ˢ (univ : Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, lex_strict_bound (hW z) (hW y)]
        omega)
    rw [a_identity_identity q hq, card_product, card_univ, Fintype.card_bool] at this
    omega
  let σ : J × Bool → J × Bool := fun x => q.symm ⟨if (q x : ℕ) % 2 = 0 then q x + 1 else q x - 1, by
    have := (q x).2; split_ifs <;> omega⟩
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else q x - 1 := fun x => by simp [σ]
  have key : ∀ x, k (σ x).1 = k x.1 := fun x => by
    have := hσ x
    split_ifs at this with c
    exacts [even _ _ this c, (even _ _ (by omega) (by omega)).symm]
  refine ⟨σ, fun x y => ?_, key, fun i j a b c => ?_⟩
  · have := hσ x
    rw [a_identity_identity q hq, a_identity_identity q hq, ← q.injective.eq_iff, Fin.ext_iff]
    split_ifs at this <;> omega
  · have up : ∀ i j, k i = k j → (σ (j, false)).2 = true → (q (i, false) : ℕ) < q (σ (j, false)) := fun i j a b => by
      refine (lt _ _).2 (.inr ⟨a.trans (key (j, false)).symm, ?_⟩)
      rw [show σ (j, false) = ((σ (j, false)).1, true) from Prod.ext rfl b]
      exact hb _ _
    have := up i j a c; have := up j i a.symm b; have := up i i rfl b; have := up j j rfl c
    have h1 := hσ (i, false); have h2 := hσ (j, false)
    refine congrArg Prod.fst (q.injective (Fin.ext ?_) : (i, false) = (j, false))
    split_ifs at h1 h2 <;> omega

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
