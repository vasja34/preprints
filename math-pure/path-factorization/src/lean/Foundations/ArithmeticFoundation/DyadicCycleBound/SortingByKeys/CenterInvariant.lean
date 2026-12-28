-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.AIdentity
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InvolutiveTest
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.Submodule

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {J submoduleSubmonoidEnd Kg : Type} [Fintype J]

def inlCondSortingByKeys (d : J → Bool ⊕ submoduleSubmonoidEnd → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def inlCondCenterInvariant (d : J → Bool ⊕ submoduleSubmonoidEnd → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def elimInrCenterInvariant (w : ℕ) (d : J → Bool ⊕ submoduleSubmonoidEnd → F) (z : J × Bool) : submoduleSubmonoidEnd ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then valuationLeOne w (cond z.2 1 0) i else valuationLeOne w (ixImpl z.1 + 2) i

lemma elim_inr_inl_cond {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ submoduleSubmonoidEnd → F} {π : J → J} (h : IsAlgebraicInlIdentityCondition d π) :
    FlipCondition (elimInrCenterInvariant w d) (inlCondCenterInvariant d) (inlCondSortingByKeys d π) := by
  have idealAIdentity : ∀ a b, a < card J + 2 → b < card J + 2 → ((fun i => valuationLeOne w a i) = (fun i => valuationLeOne w b i) ↔ a = b) :=
    fun a b ha hb => ⟨fun e => by rw [← k_identity (ha.trans_le hw), show valuationLeOne w a = valuationLeOne w b from e, k_identity (hb.trans_le hw)],
      fun e => by rw [e]⟩
  have small : ∀ b : Bool, cond b 1 0 < 2 := by decide
  rintro ⟨i, a⟩ ⟨j, b⟩
  have := card_strict_bound_involutive_test i; have := card_strict_bound_involutive_test j; have := small a; have := small b
  simp only [elimInrCenterInvariant, inlCondCenterInvariant, inlCondSortingByKeys, Sum.elim_eq_iff]
  by_cases hi : d i (.inl true) = 1 <;> by_cases hj : d j (.inl true) = 1 <;>
    simp only [hi, hj, ite_true, ite_false, Prod.mk.injEq] <;> rw [idealAIdentity _ _ (by omega) (by omega)]
  · obtain ⟨r, m⟩ := (h i).2.2 hi
    have m := m j
    simp only [InlInrCondition, hi, hj, true_and, ← funext_iff] at m
    rw [m]
    refine ⟨fun ⟨⟨e, c⟩, r'⟩ => ⟨e.resolve_left fun q => r' (by rw [q]), ?_⟩, fun ⟨e, c⟩ => ?_⟩
    · revert c; cases a <;> cases b <;> simp
    · exact ⟨⟨.inr e, by rw [c]⟩, e ▸ r⟩
  · exact iff_of_false (fun e => by omega) fun e => hj (((h i).2.2 hi).2 j |>.2 (.inr e.1)).2.1
  · exact iff_of_false (fun e => by omega) fun e => hi (e.1 ▸ hj)
  · rw [add_left_inj, injective_in_proof_involutive_test.eq_iff]
    refine ⟨fun ⟨⟨_, e⟩, c⟩ => ⟨e.symm, ?_⟩, fun ⟨e, c⟩ => ⟨⟨by rw [e], e.symm⟩, ?_⟩⟩
    · revert c; cases a <;> cases b <;> simp
    · subst c; cases a <;> simp

omit [Fintype J] in
lemma succ_gt_center_invariant {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, normedFieldEqNorm (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    FlipCondition (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := fun x y => by
  have := ZMod.val_lt (p x 0); have := ZMod.val_lt (p y 0)
  beta_reduce
  rw [← h, ← hp, ← hp, succ_identity_sum_fin_eq_sum_range_extend_injective, succ_identity_sum_fin_eq_sum_range_extend_injective, ← injective_in_proof.eq_iff, Ne, ← (ZMod.val_injective 2).eq_iff]
  omega

omit [Fintype J] in
lemma disjoint_eq_polynomial_iff {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have fst : ∀ j, ¬ (σ (j, false)).2 = true → ((σ (j, false)).1, false) = σ (j, false) := fun j h =>
    Prod.ext rfl (Bool.eq_false_iff.2 h).symm
  have a := card_sdiff_add_card_eq_card (show A ⊆ C from fun j h => (hA j h).1)
  have b := card_filter_add_card_filter_not (s := A) fun j => (σ (j, false)).2 = true
  have c : #{j ∈ A | (σ (j, false)).2 = true} ≤ 1 := card_le_one.2 fun i hi j hj =>
    h1 i (hA i (mem_filter.1 hi).1).1 j (hA j (mem_filter.1 hj).1).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have d : #{j ∈ A | ¬ (σ (j, false)).2 = true} ≤ #(C \ A) := by
    refine card_le_card_of_injOn (fun j => (σ (j, false)).1) (fun j hj => ?_) fun i hi j hj e => ?_
    · obtain ⟨j1Impl, j2Impl⟩ := mem_filter.1 hj
      refine mem_sdiff.2 ⟨hC j (hA j j1Impl).1, fun h => ?_⟩
      have := (hA _ h).2
      rw [fst j j2Impl, hs, (hA j j1Impl).2] at this
      simp at this
    · refine congrArg Prod.fst (hσ ?_ : (i, false) = (j, false))
      rw [← fst i (mem_filter.1 hi).2, ← fst j (mem_filter.1 hj).2, show (σ (i, false)).1 = _ from e]
  omega

variable [Fintype submoduleSubmonoidEnd] [Fintype Kg]

def centerInvariant (c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype submoduleSubmonoidEnd] in
lemma center_invariant_iff_inl_center_invariant (c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) (i j : J) : normedFieldEqNorm (centerInvariant c i) = normedFieldEqNorm (centerInvariant c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [injective_in_proof.eq_iff, funext_iff, (Fintype.equivFin _).surjective.forall]
  simp [centerInvariant]

def condCard (z : J × Bool) : ℕ := cond z.2 (card J) 0 + ixImpl z.1
lemma cond_card_injective : (condCard : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have := card_strict_bound_involutive_test i; have := card_strict_bound_involutive_test j
  cases a <;> cases b <;> simp only [condCard, cond] at h
  exacts [by rw [injective_in_proof_involutive_test (show ixImpl i = ixImpl j by omega)], by omega, by omega, by rw [injective_in_proof_involutive_test (show ixImpl i = ixImpl j by omega)]]
lemma cond_card_lt_card (z : J × Bool) : condCard z < 2 * card J := by
  have := card_strict_bound_involutive_test z.1
  unfold condCard
  cases z.2 <;> simp only [cond] <;> omega

lemma log_bound {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have := Nat.two_pow_pos σ
  rw [pow_add]; omega

lemma inl_eq_inl_cond {σ : ℕ} (hJImpl : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) x / 2 =
      aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) y / 2 ∧
      aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) x % 2 ≠
      aIdentity (fun z => normedFieldEqNorm (centerInvariant c z.1) * 2 ^ (σ + 2) + condCard z) y % 2 ↔ y = ν c x) :
    SubmoduleSystem (fun x : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J → F => IsAlgebraicInlIdentityCondition (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      resultantIffRoots (inlCondSortingByKeys (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, one_gt, fun x _ => by simp [funext_iff]⟩
  let ι := (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2))
  let c := fun (x : ι → F) i => x (.inl (.inl i))
  let d := fun (x : ι → F) j k => x (.inl (.inl (j, .inl k)))
  let u := fun (x : ι → F) z k => x (.inr (z, k))
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by simpa [mul_comm] using (log_bound hJImpl).1
  have hd : ∀ z : J × Bool, condCard z < 2 ^ (σ + 2) := fun z => (cond_card_lt_card z).trans (log_bound hJImpl).1
  have f1 : SubmoduleValCondition _ fun x => adjoinEqTop (∀ z, u x z (.inl false) = inlCondCenterInvariant (d x) z) := submodule_gt fun z =>
    submodule_gt_arg_comp (g := (d · z.1 (.inl true))) (k := (d · z.1 (.inl false))) (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _)
      fun o a r => o = if a = 1 then r else cond z.2 1 0
  have f2 := card_gt_a_identity hX cond_card_injective hd (k := fun x z => centerInvariant (c x) z.1) (p := fun x z i => u x z (.inr i))
    (fun _ _ => .exists_arithmetic_abelian_heights _) fun _ _ => .exists_arithmetic_abelian_heights _
  have f3Impl := submodule_system_identity_involutive_test hX (T := fun x => elimInrCenterInvariant (σ + 2) (d x)) (S := fun x z (i : Fin (σ + 1)) => u x z (.inr i.succ))
    (r := fun x z => u x z (.inl false)) (r' := fun x z => u x z (.inr 0)) (o := fun x z => u x z (.inl true))
    (by
      rintro z (k | i)
      exacts [.exists_arithmetic_abelian_heights _, CompCondition.map (Φ := (d · z.1 (.inl true))) (.exists_arithmetic_abelian_heights _) fun a => if a = 1 then _ else _])
    (fun _ _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _) (fun _ => .exists_arithmetic_abelian_heights _)
    (fun x => inlCondSortingByKeys (d x) (π (c x))) fun x => ν (c x)
  have f4 : SubmoduleValCondition _ fun x : ι → F => adjoinEqTop (∀ j, x (.inl (.inr j)) = u x (j, false) (.inl true) + d x j (.inl false)) :=
    submodule_gt fun j => submodule_gt_arg_comp (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) (.exists_arithmetic_abelian_heights _) fun o a r => o = a + r
  refine (SubmoduleSystem.elim ((SubmoduleSystem.subring_linear_map (submodule_gt_host f1 f2) fun _ _ => .rfl).dep_gt ((f3Impl.mono le_rfl (fun x h => ⟨?_, ?_⟩)
    fun _ _ => .rfl).dep_gt (SubmoduleSystem.subring_linear_map f4 fun _ _ => .rfl)))
    (fun x t => t.2.elim (fun b => cond b (resultantIffRoots (inlCondSortingByKeys (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (ν fun i => x (.inl i)) t.1) (inlCondCenterInvariant (fun j k => x (.inl (j, .inl k))) t.1))
      (valuationLeOne (σ + 2) (aIdentity (fun z => normedFieldEqNorm (centerInvariant (fun i => x (.inl i)) z.1) * 2 ^ (σ + 2) + condCard z) t.1)))
    fun x b h => ?_).mono ?_ (fun _ h => h) fun _ _ => .rfl
  · rw [funext h.2.1]; exact elim_inr_inl_cond (log_bound hJImpl).2 h.1
  · exact succ_gt_center_invariant h.2.2 (hν _)
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool]
    generalize card J = n, card submoduleSubmonoidEnd = k, card Kg = g
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : 3000 * (n * 2) * (2 + g + 2 * (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        3000 * (n * 2) * (7 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a2 : 20000 * (n * 2) * (k + (σ + 2) + (σ + 1) + (σ + 2) + 1) * (σ + 2 + 2) ^ 2 ≤
        20000 * (n * 2) * (6 * β) * (4 * β) ^ 2 := by gcongr <;> omega
    have a3 : n * (σ + 1) ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow three_ne_zero β))
    rw [← hβ]
    nlinarith [Nat.zero_le (n * σ)]
  simp only [c, d, u, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨funext ?_, funext fun j => by rw [h4, h3]⟩, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨z, (_ | _) | i⟩
    exacts [h1 z, h3 z, congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (h2 z)) i]
  · subst h1
    exact ⟨⟨fun _ => rfl, fun z => k_identity ((a_identity_le_card _ z).trans_lt hX)⟩, fun _ => rfl, congrFun h2⟩

lemma inl_bound {σ : ℕ} (hJImpl : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F) → J → F,
    SubmoduleCard (10 ^ 8 * card J * (card submoduleSubmonoidEnd + card Kg + σ + 1) ^ 3) t ∧ ∀ c, RangeRenaming (fun j k => c (j, .inl k)) →
      (∀ i j, InlInrCondition (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨0, submodule_in_proof_const one_gt fun x => by simp [funext_iff], fun c _ => ⟨fun i => isEmptyElim i, by simp⟩⟩
  choose π hπ using fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F => fderiv_identity fun j k => c (j, .inl k)
  choose ν hNeArithmeticAction hLeAddLeftIdentity hPowIdentityArithmeticAction using fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F => algebra_map_identity_a_identity (fun j => normedFieldEqNorm (centerInvariant c j)) cond_card_injective
    (W := 2 ^ (σ + 2)) (fun z => (cond_card_lt_card z).trans (log_bound hJImpl).1) fun i j => by
      have := card_strict_bound_involutive_test i
      simp only [condCard, cond]; omega
  have vandermondeEqProd : SubmoduleValCondition _ fun c : J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kg) → F => adjoinEqTop (RangeRenaming fun j k => c (j, .inl k)) :=
    submodule_in_proof_const (submodule_gt_ring (submodule_in_proof_submodule (Kv := Empty) le_rfl hJImpl le_rfl) fun p => (p.1, p.2.map id Empty.elim)) fun c => by
      simp [prImpl]
  have inlGt := SubmoduleSystem.disjoint_union_impl (g := fun c j => resultantIffRoots (inlCondSortingByKeys (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) +
    c (j, .inl (.inl false))) vandermondeEqProd ((inl_eq_inl_cond hJImpl π ν hNeArithmeticAction).mono le_rfl (fun _ h => hπ _ h) fun _ _ => .rfl)
  refine ⟨_, submodule_in_proof_submodule_system inlGt ?_, fun c hc => ?_⟩
  · have := Fintype.card_pos (α := J)
    simp only [Fintype.card_empty]
    generalize card J = n, card submoduleSubmonoidEnd = k, card Kg = g at *
    obtain ⟨β, hβ⟩ : ∃ β, β = k + g + σ + 1 := ⟨_, rfl⟩
    have a1 : n * (k + 0 + 2 * σ + 4) * (σ + 1) ^ 2 ≤ n * (4 * β) * β ^ 2 := by gcongr <;> omega
    have a2 : n * 1 ≤ n * β ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [← hβ]
    nlinarith
  have m1 := elim_inr_inl_cond (log_bound hJImpl).2 (hπ c hc)
  have prodEqMul := succ_gt_center_invariant (w := σ + 1) (fun z => k_identity ((a_identity_le_card _ z).trans_lt
    (by simpa [mul_comm] using (log_bound hJImpl).1))) (hNeArithmeticAction c)
  have fl := add_identity_involutive_test m1.x_identity_submodule_system m1.eval_iff_filter prodEqMul.x_identity_submodule_system prodEqMul.eval_iff_filter
  simp only [ite_eq_left hc]
  refine ⟨fun i j m => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨r, e⟩ := (hπ c hc i).2.2 m.1
    rcases (e j).1 m with rfl | rfl
    · rfl
    have := (fl (i, false)).1
    rw [inlCondSortingByKeys, ite_eq_left m.1] at this
    have two : ∀ s a b : F, a ≠ b → s + a = s + 1 + b := by decide
    exact this ▸ two _ _ _ r
  · refine disjoint_eq_polynomial_iff (v := v - ρ) (Function.Involutive.injective prodEqMul.x_identity_submodule_system) (fun z => (fl z).2) (fun j h => ?_)
      (fun i a j b => ?_) fun j h => ?_ <;> simp only [mem_filter, mem_univ, true_and] at *
    · have := (center_invariant_iff_inl_center_invariant c _ _).1 (hLeAddLeftIdentity c (j, false))
      simpa only [this.1, this.2] using h
    · refine hPowIdentityArithmeticAction c i j ((center_invariant_iff_inl_center_invariant c _ _).2 ⟨?_, fun t => (a.2.2 t).trans (b.2.2 t).symm⟩)
      rintro (_ | _)
      exacts [a.2.1.trans b.2.1.symm, a.1.trans b.1.symm]
    · exact ⟨h.1, by rw [← h.2, h.1.2.1, add_sub_cancel_right]⟩

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
