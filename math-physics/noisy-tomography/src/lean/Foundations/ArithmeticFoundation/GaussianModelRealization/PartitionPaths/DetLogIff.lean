-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import Mathlib

@[expose] public section

open Finset
namespace ArithmeticProofFramework.FlatRealization.EqOfMulEqMulRightCardSubtypeTheory

variable {X X' Z Z' G : Type*} [DecidableEq Z] [DecidableEq Z']

theorem image_identity_det_log_iff {s : Finset X} {f : X → Z} {f' : X → Z'} (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    #(s.image f) = #(s.image f') := by
  classical
  have h₁ : #((s.image fun a => (f a, f' a)).image Prod.fst) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext e ((h a ha b hb).1 e)
  have h₂ : #((s.image fun a => (f a, f' a)).image Prod.snd) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext ((h a ha b hb).2 e) e
  rw [image_image] at h₁ h₂
  exact h₁.trans h₂.symm

variable [Fintype X] [Group G] [MulAction G X]

def AddSubmonoidEuclideanSpaceCondition (G : Type*) [Group G] [MulAction G X] (L : X → Z) : Prop :=
  ∀ (g : G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'

def detLogIff (L L' : X → Z) (z : Z) : Finset Z := image L {ω | L' ω = z}

theorem image_mul_action_eq {L L' : X → Z} (hL : AddSubmonoidEuclideanSpaceCondition G L) (hL' : AddSubmonoidEuclideanSpaceCondition G L') (g : G) (ω : X) :
    #(detLogIff L L' (L' (g • ω))) = #(detLogIff L L' (L' ω)) := by
  classical
  have : ({η | L' η = L' (g • ω)} : Finset X) = image (g • ·) {η | L' η = L' ω} := by
    ext η
    obtain ⟨η, rfl⟩ := MulAction.surjective g η
    simp [hL' g]
  rw [detLogIff, this, image_image]
  exact image_identity_det_log_iff fun a _ b _ => hL g a b

omit [Group G] [MulAction G X] in
theorem univ_identity_det_log_iff {L L' : X → Z} (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(detLogIff L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext z
    simp only [detLogIff, mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨ω, e⟩ => ⟨_, ⟨ω, rfl⟩, ω, rfl, e⟩, fun ⟨_, _, ω, _, e⟩ => ⟨ω, e⟩⟩
  · intro z _ z' _ hNeInProof
    refine disjoint_left.2 fun y hy hy' => hNeInProof ?_
    simp only [detLogIff, mem_image, mem_filter, mem_univ, true_and] at hy hy'
    obtain ⟨ω, rfl, rfl⟩ := hy
    obtain ⟨ω', rfl, e⟩ := hy'
    exact h _ _ e.symm

omit [DecidableEq Z] in
theorem aeval_eq_polynomial_det_log_iff (s : Finset Z) : ∃ φ : Z → ℕ, Set.InjOn φ s ∧ ∀ z ∈ s, φ z < #s := by
  classical
  refine ⟨fun z => if hz : z ∈ s then s.equivFin ⟨z, hz⟩ else 0, fun z hz z' hz' e => ?_, fun z hz => by simp [hz]⟩
  simp only [mem_coe.1 hz, mem_coe.1 hz', dite_true] at e
  simpa using s.equivFin.injective (Fin.ext e)

variable [MulAction.IsPretransitive G X] [Nonempty X]

theorem univ_iff {L L' : X → Z} (hL : AddSubmonoidEuclideanSpaceCondition G L) (hL' : AddSubmonoidEuclideanSpaceCondition G L')
    (h : ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n : ℕ) (f : X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  obtain ⟨dimSelfSumOfIsEmpty⟩ := ‹Nonempty X›
  have hn (ω : X) : #(detLogIff L L' (L' ω)) = #(detLogIff L L' (L' dimSelfSumOfIsEmpty)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G dimSelfSumOfIsEmpty ω
    exact image_mul_action_eq hL hL' g dimSelfSumOfIsEmpty
  have hmem {ω ω' : X} (e : L' ω = L' ω') : L ω ∈ detLogIff L L' (L' ω') := mem_image_of_mem _ (by simpa using e)
  choose φ hφ hlt using fun z => aeval_eq_polynomial_det_log_iff (detLogIff L L' z)
  refine ⟨#(detLogIff L L' (L' dimSelfSumOfIsEmpty)), fun ω => ⟨φ (L' ω) (L ω), hn ω ▸ hlt _ _ (hmem rfl)⟩, ?_, fun ω ω' => ?_⟩
  · rw [univ_identity_det_log_iff h, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
    exact hn ω
  · rw [Fin.mk.injEq]
    refine ⟨fun e => ⟨h _ _ e, by rw [h _ _ e, e]⟩, fun ⟨e', e⟩ => ?_⟩
    rw [e'] at e
    exact hφ _ (hmem e') (hmem rfl) e

theorem derivation_identity {q : ℕ} (L : Fin (q + 1) → X → Z) (hL : ∀ m, AddSubmonoidEuclideanSpaceCondition G (L m))
    (h : ∀ (i : Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0 : Function.Injective (L 0)) (hq : ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n : Fin q → ℕ) (e : X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  classical
  choose n f hn hf using fun i : Fin q => univ_iff (hL i.castSucc) (hL i.succ) (h i)
  have hle (i i' : Fin q) : i.castSucc ≤ i'.castSucc ↔ i' = i ∨ i.succ ≤ i'.castSucc := by
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hlast (i : Fin q) : ¬ Fin.last q ≤ i.castSucc := (Fin.castSucc_lt_last i).not_ge
  have hlab (ω ω' : X) (m) : L m ω = L m ω' ↔ ∀ i : Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction with
    | last => simp [hq ω ω', hlast]
    | cast i ih => simp only [hf, ih, hle, or_imp, forall_and, forall_eq, and_comm]
  have hcard (m) : #(univ.image (L m)) = ∏ i with m ≤ i.castSucc, n i := by
    induction m using Fin.reverseInduction with
    | last =>
      obtain ⟨dimSelfSumOfIsEmpty⟩ := ‹Nonempty X›
      rw [filter_false_of_mem fun i _ => hlast i, prod_empty, funext fun ω => hq ω dimSelfSumOfIsEmpty, image_const univ_nonempty,
        card_singleton]
    | cast i ih =>
      have : univ.filter (fun i' : Fin q => i.castSucc ≤ i'.castSucc) =
          insert i (univ.filter fun i' : Fin q => i.succ ≤ i'.castSucc) := by
        ext i'
        simp only [mem_filter, mem_univ, true_and, mem_insert, hle]
      rw [hn, ih, this, prod_insert (by simp)]
  have hbij : Function.Bijective fun ω i => f i ω := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ω ω' e => h0 ((hlab ω ω' 0).2 fun i _ => congrFun e i), ?_⟩
    rw [← card_univ, ← card_image_of_injective univ h0, hcard]
    simp
  exact ⟨n, Equiv.ofBijective _ hbij, hn, fun m ω ω' => hlab ω ω' m⟩

end ArithmeticProofFramework.FlatRealization.EqOfMulEqMulRightCardSubtypeTheory
