-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.SubmoduleSystem
public import ArithmeticFoundation.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne k_identity pow_strict_bound injective_in_proof sum_identity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZeroSValid

variable {ι X submoduleSubmonoidEnd subringInvolutiveTest : Type} [Fintype X]

def ixImpl (z : X) : ℕ := Fintype.equivFin X z
lemma injective_in_proof_involutive_test : (ixImpl : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma card_strict_bound_involutive_test (z : X) : ixImpl z < card X := Fin.is_lt _

def epsilonInvolutiveTest (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, ComplIsComplStepRevData (ixImpl y) (a (ρ y)) (a y)

lemma iff_epsilon_card (ρ : Equiv.Perm X) : (∀ y i, epsilonInvolutiveTest ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (b (ρ y)) (b y)) ↔ b = epsilonInvolutiveTest ρ) ∧
    ∀ y z, epsilonInvolutiveTest ρ y 0 = epsilonInvolutiveTest ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := exists_equiv_perm ρ⁻¹ ixImpl injective_in_proof_involutive_test card_strict_bound_involutive_test
  have a4Impl : ∀ b : X → Fin 3 → ℕ, (∀ y, ComplIsComplStepRevData (ixImpl y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => ComplIsComplStepRevData (ixImpl (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (a4Impl a).2 rfl
  obtain rfl : epsilonInvolutiveTest ρ = a := (a4Impl _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, ComplIsComplStepRevData (ixImpl y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, epsilonInvolutiveTest ρ y 1 = n → ∃ u, epsilonInvolutiveTest ρ u 1 = 0 ∧ epsilonInvolutiveTest ρ u 0 = epsilonInvolutiveTest ρ y 0 ∧ ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold ComplIsComplStepRevData at this
      obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, wittVector.of_apply_right⟩
  refine ⟨a1, a4Impl, fun y z h => ?_⟩
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact wittVector.symm.trans v3

omit [Fintype X] in
lemma pow_distinct_involutive_test {μ σ : X → X} (hμ : μ.Involutive) (hZDistinctInvolutiveTest : ∀ z, μ z ≠ z) (hZDistinct : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => hZDistinctInvolutiveTest z h.symm
  | one => exact fun z h => hZDistinct z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def resultantIffRoots (μ σ : X → X) (z : X) : F := adjoinEqTop (epsilonInvolutiveTest (μ ∘ σ) z 0 < epsilonInvolutiveTest (μ ∘ σ) (μ z) 0)

lemma add_identity_involutive_test {μ σ : X → X} (hμ : μ.Involutive) (hZDistinctInvolutiveTest : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (hZDistinct : ∀ z, σ z ≠ z)
    (z : X) : resultantIffRoots μ σ (μ z) = resultantIffRoots μ σ z + 1 ∧ resultantIffRoots μ σ (σ z) = resultantIffRoots μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := iff_epsilon_card (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, epsilonInvolutiveTest (μ ∘ σ) (μ (σ y)) 0 = epsilonInvolutiveTest (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : epsilonInvolutiveTest (μ ∘ σ) z 0 ≠ epsilonInvolutiveTest (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact pow_distinct_involutive_test hμ hZDistinctInvolutiveTest hZDistinct hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [resultantIffRoots, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma submodule_eq_pow_identity [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, CompCondition (a · i))
    (hb : ∀ i, CompCondition (b · i)) : SubmoduleValCondition (400 * (w + 1)) fun x =>
      adjoinEqTop (ComplIsComplStepRevData e (fun i => normedFieldEqNorm fun t => b x (i, t)) fun i => normedFieldEqNorm fun t => a x (i, t)) := by
  have v : CompCondition fun z : ι ⊕ Unit → F => z (.inr ()) := .exists_arithmetic_abelian_heights _
  have z : ∀ i : Fin w, CompCondition fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, CompCondition fun _ : ι ⊕ Unit → F => valuationLeOne w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).support_eq_algebra_map (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).support_eq_algebra_map (κ := ι ⊕ Unit) Sum.inl
  have test := submodule_identity_sum_fin_eq_sum_range_extend_injective v (submodule_gt_host (submodule_gt_add w (B 1) z (A 1) (.const 1)) (submodule_gt_add w (A 2) z (B 2) (.const 1)))
    (submodule_gt_host (submodule_gt_add w c z (A 0) (.const 0)) (submodule_gt_host (submodule_gt_add w z z (A 1) (.const 0)) (submodule_gt_add w z z (B 2) (.const 0))))
  simp only [submodule_in_proof_sum_fin_eq_sum_range_extend_injective] at test
  refine submodule_in_proof_arg_comp (submodule_gt_start (submodule_gt_host (submodule_gt_host (submodule_gt_add w (B 0) z (A 0) (.const 0)) (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (A 0) c (.const 0) v)) test)
    (fun x _ => adjoinEqTop (normedFieldEqNorm (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : normedFieldEqNorm (0 : Fin w → F) = 0 := by simp [sum_identity]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, k_identity he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, iff_a_identity, ComplIsComplStepRevData]
  eta_reduce
  generalize (normedFieldEqNorm fun t => a x (0, t)) = a0, (normedFieldEqNorm fun t => a x (1, t)) = a1, (normedFieldEqNorm fun t => a x (2, t)) = a2,
    (normedFieldEqNorm fun t => b x (0, t)) = b0Impl, (normedFieldEqNorm fun t => b x (1, t)) = b1_impl, (normedFieldEqNorm fun t => b x (2, t)) = b2_impl, (u () = 1) = g
  clear test
  grind

lemma submodule_system_identity_involutive_test [Fintype submoduleSubmonoidEnd] [Fintype subringInvolutiveTest] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → submoduleSubmonoidEnd → F}
    {S : (ι → F) → X → subringInvolutiveTest → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, CompCondition (T · z k)) (hS : ∀ z k, CompCondition (S · z k))
    (hr : ∀ z, CompCondition (r · z)) (hr' : ∀ z, CompCondition (r' · z)) (ho : ∀ z, CompCondition (o · z)) (μ σ : (ι → F) → X → X) :
    SubmoduleSystem (fun x => FlipCondition (T x) (r x) (μ x) ∧ FlipCondition (S x) (r' x) (σ x))
      (20000 * card X * (card submoduleSubmonoidEnd + card subringInvolutiveTest + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = resultantIffRoots (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, one_gt, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, CompCondition (U n · z i) := fun _ _ _ => .exists_arithmetic_abelian_heights _
  have f1 := submodule_system_identity_submodule_system hX.le (fun z k => (hT z k).support_eq_algebra_map Sum.inl) (fun z => (hr z).support_eq_algebra_map Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := submodule_system_identity_submodule_system hX.le (fun z k => (hS z k).support_eq_algebra_map Sum.inl) (fun z => (hr' z).support_eq_algebra_map Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have f3Impl := submodule_gt fun z => submodule_gt_host (submodule_eq_pow_identity ((card_strict_bound_involutive_test z).trans hX) (u 0 z) (u 2 z))
    (DyadicCycleBound.submoduleSubmoduleGtSlotsIdle.submodule_gt_const w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).support_eq_algebra_map Sum.inl))
  refine (SubmoduleSystem.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).dep_gt ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).dep_gt (SubmoduleSystem.subring_linear_map f3Impl fun _ _ => .rfl))) (fun x t => valuationLeOne w (epsilonInvolutiveTest (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card submoduleSubmonoidEnd = k, card subringInvolutiveTest = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := iff_epsilon_card (Function.Involutive.toPerm _ h.1.x_identity_submodule_system * Function.Involutive.toPerm _ h.2.x_identity_submodule_system)
  have extInvolutiveTest : ∀ y i, normedFieldEqNorm (valuationLeOne w (epsilonInvolutiveTest (μ x ∘ σ x) y i)) = epsilonInvolutiveTest (μ x ∘ σ x) y i := fun y i => k_identity ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, resultantIffRoots, iff_a_identity]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, normedFieldEqNorm (fun t => b (0, z, i, t)) = epsilonInvolutiveTest (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => normedFieldEqNorm fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (e0 z i)) t, (e1 ..).trans (congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (e0 _ i)) t),
      (e2 ..).trans (congrFun (a_identity_sum_fin_eq_sum_range_extend_injective (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, extInvolutiveTest]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end ArithmeticProofFramework.DyadicCycleBound.GalIsDedekindDomainTheory
