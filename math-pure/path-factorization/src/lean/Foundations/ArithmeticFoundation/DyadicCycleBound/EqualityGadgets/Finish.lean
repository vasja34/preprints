-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.DyadicCycleBound.EqualityGadgets.GaussianRealDistConditionMono

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentitySumsOverCutAndInteriorCoordinates Classical
open MulUnusedSectionVarsTheory (BinaryVector)
open W (F)
open Fintype (card)


noncomputable section

def elimCardFinish (G₁ G : Type) [Fintype G₁] [Fintype G] (q : Option (G₁ ⊕ G)) : ℕ :=
  q.elim (card G₁ * card G) (Sum.elim (fun _ => card G) fun _ => card G₁)
abbrev ElimCard (G₁ G : Type) [Fintype G₁] [Fintype G] := Σ q, Fin (elimCardFinish G₁ G q)

namespace UnusedVariablesUnusedSectionVarsTheory
variable {H D G₁ G : Type} [Fintype H] [Fintype D] [Fintype G₁] [Fintype G]

theorem finish [Nonempty G₁] [Nonempty G] (port : D × Bool ↪ H) (g : G₁ ⊕ G → Equiv.Perm H) (c : ℕ) :
    ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X X' R Λ : Type) [Fintype X] [Fintype X'] [Fintype R] [Fintype Λ]
    (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (lab : R → Option (ℕ × Bool)) (V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame)
    (ne : D → X' → (R → F) → ℕ) (ce : D → Bool → Fin 𝒜.z → Λ) (be : X' → (R → F) → H × (G₁ ⊕ G) → ℕ)
    (padicIntDistinct : H → (H × (G₁ ⊕ G)) × Fin 𝒜.z → Λ) (K N submoduleValuationCondition : ℕ) (Ψ : ℝ), DepSubmoduleSubgroupEquivDepData 𝒜.P 𝒜.k 𝒜.f lab V →
    (∀ k o, MonoCondition 𝒜.Γ c (ne k o)) → (∀ o p, MonoCondition 𝒜.Γ c (be o · p)) →
    MvPolynomialMvPolynomialIdentity 𝒜 c N (ValuationCondition 𝒜.σ₁ lab) V (fun ω (a : X → Λ → 𝒜.W) => adjoinEqTop ((∀ k o (j : Fin 𝒜.z), j < ne k o ω →
      a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
      ∀ o, SubmoduleCompletion (condInProof g) (be o ω) fun v s => a (ε (o, v)) (padicIntDistinct v s))) →
    (∀ k o ω, ne k o ω ≤ K) → (∀ o ω p, be o ω p ≤ K) → c' * (K + 1) < 𝒜.z →
    (∀ ω, ValuationCondition 𝒜.σ₁ lab ω → ∑ k, ∑ o, ne k o ω + ∑ o, ∑ p, be o ω p ≤ submoduleValuationCondition) →
    (∀ ω, ValuationCondition 𝒜.σ₁ lab ω → ((∑ k, ∑ o, ne k o ω ^ 2 + ∑ o, (card G₁ * ∑ u, ∑ i, be o ω (u, .inl i) ^ 2 +
      card G * ∑ u, ∑ i, be o ω (u, .inr i) ^ 2) : ℕ) : ℝ) ≤ Ψ) →
    ∃ (pm : ElimCard G₁ G → H → Equiv.Perm X') (elimCardEquiv : ElimCard G₁ G → Equiv.Perm H),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      GaussianRealDistCondition 𝒜 c' (card R) (N + 6 * submoduleValuationCondition) (valuation_lt_one_gaussian_real_dist_condition_mono fun k => equivPermCondPort ε (pm k) (elimCardEquiv k)) (c' * (K + 1))
        (2 * (Ψ / (card G₁ * card G)) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm (Option (G₁ ⊕ G)) Unit (elimCardFinish G₁ G)
    (by rintro (_ | _ | _) <;> simp [elimCardFinish, Fintype.card_pos]) c one_pos
  refine ⟨c', fun 𝒜 X X' R Λ _ _ _ _ π' ε lab V ne ce be padicIntDistinct K N submoduleValuationCondition Ψ hR one_mem_pow pow_bound_in_proof h b1_impl b2_impl hz hW hΨ => ?_⟩
  have hi : Function.Injective fun k => port (k, false) := fun a b h => by simpa using h
  let fl : Equiv.Perm H := Equiv.Perm.viaEmbedding ((Equiv.refl D).prodCongr (Equiv.swap false true)) port
  let pm : H → Equiv.Perm X' := Function.extend (fun k => port (k, false)) π' 1
  let mid : (D → ℕ) → H → Bd 𝒜.z Λ := fun s u => Function.extend (fun k => port (k, false))
    (fun k => (s k, (false, true), ce k))
    (fun u => (0, (false, true), fun _ j => padicIntDistinct u ((u, .inl (Classical.arbitrary G₁)), j))) u
  have m1 : ∀ s k, mid s (port (k, false)) = (s k, (false, true), ce k) := fun s k => hi.extend_apply ..
  have prodEqMul : ∀ s u, (¬ ∃ k, port (k, false) = u) →
      mid s u = (0, (false, true), fun _ j => padicIntDistinct u ((u, .inl (Classical.arbitrary G₁)), j)) :=
    fun s u hu => Function.extend_apply' _ _ _ hu
  have maxLeMaxRightMap : ∀ s (φ : ℕ → ℕ), φ 0 = 0 → ∑ u, φ (mid s u).1 = ∑ k, φ (s k) := fun s φ h =>
    (Fintype.sum_of_injective _ hi _ _ (fun u hu => by rw [prodEqMul s u hu, h]) fun k => by rw [m1]).symm
  have modelInProof : ∀ s u, (mid s u).valuationGrindPerm = (mid s u).1 := fun s u => by
    simp only [mid, Function.extend_def]; split_ifs <;> rfl
  have hG : (0 : ℝ) < card G := by exact_mod_cast Fintype.card_pos
  have hG' : (0 : ℝ) < card G₁ := by exact_mod_cast Fintype.card_pos
  have key := hn 𝒜 X X R Λ (valuation_lt_one_gaussian_real_dist_condition_mono fun q : Option (G₁ ⊕ G) => equivPermCondPort ε (q.elim pm fun _ => 1) (q.elim fl g))
    (fun q _ x ω => q.elim (mid (fun k => ne k (ε.symm x).1 ω) (ε.symm x).2) fun i =>
      (be (ε.symm x).1 ω ((ε.symm x).2, i), (false, true),
        fun b j => padicIntDistinct (condInProof g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j))) K N submoduleValuationCondition (Ψ / (card G₁ * card G))
    lab V hR (injective_in_proof_grind_perm _) ?_ (h.congr fun ω a => ?_) ?_ hz (fun ω hω => ?_) fun ω hω => ?_
  · refine ⟨fun k => k.1.elim pm fun _ => 1, fun k => k.1.elim fl g, ?_, one_add_one_eq_two (R := ℝ) ▸ key⟩
    rintro ⟨_ | _, _⟩ u
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        exact .inr ⟨k, hi.extend_apply ..⟩
      · exact .inl (Function.extend_apply' _ _ _ hu)
    · exact .inl rfl
  · rintro (_ | i) _ x
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        exact ((one_mem_pow k (ε.symm x).1).map fun s => ((s, (false, true), ce k) : Bd _ _)).congr fun ω => by
          simp only [Option.elim, ← hk, m1]
      · exact (MonoCondition.const _).congr fun ω => prodEqMul (fun k => ne k (ε.symm x).1 ω) _ hu
    · exact (pow_bound_in_proof (ε.symm x).1 ((ε.symm x).2, i)).map fun s => ((s, (false, true),
        fun b j => padicIntDistinct (condInProof g ((ε.symm x).2, i) b) (((ε.symm x).2, i), j)) : Bd _ _)
  · simp only [Option.forall, ε.surjective.forall, Prod.forall, Equiv.symm_apply_apply, Option.elim,
      forall_const, hPowIdentitySumsOverCutAndInteriorCoordinates.SubmoduleCompletion]
    refine propext_exacts_eq (and_congr ⟨fun H k o => ?_, fun H o u => ?_⟩ ?_)
    · simpa [m1, pm, fl, valuation_lt_one_gaussian_real_dist_condition_mono, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H o (port (k, false))
    · by_cases hu : ∃ k, port (k, false) = u
      · obtain ⟨k, rfl⟩ := hu
        simpa [m1, pm, fl, valuation_lt_one_gaussian_real_dist_condition_mono, hi.extend_apply, Equiv.Perm.viaEmbedding_apply] using H k o
      · simp [prodEqMul _ _ hu]
    · simp only [valuation_lt_one_gaussian_real_dist_condition_mono, Bool.cond_true, Bool.cond_false, equiv_perm_identity_cond_port, condInProof, id]
      exact ⟨fun H o u i => H i o u, fun H i o u => H o u i⟩
  · rintro (_ | i) _ x ω
    · by_cases hu : ∃ k, port (k, false) = (ε.symm x).2
      · obtain ⟨k, hk⟩ := hu
        simpa only [Option.elim, ← hk, m1] using b1_impl ..
      · simp [prodEqMul _ _ hu]
    · exact b2_impl ..
  · refine le_trans (le_of_eq ?_) (hW ω hω)
    simp only [Fintype.sum_option, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique]
    congr 1
    · rw [sum_comm (s := (univ : Finset D))]
      exact sum_congr rfl fun o _ => maxLeMaxRightMap _ id rfl
    · rw [sum_comm]
      exact sum_congr rfl fun o _ => sum_comm
  · have mvPolynomialInProof := hΨ ω hω
    have k1Impl : ∑ o, ∑ u, ((mid (fun k => ne k o ω) u).valuationGrindPerm : ℝ) ^ 2 = ∑ k, ∑ o, (ne k o ω : ℝ) ^ 2 := by
      rw [sum_comm (s := (univ : Finset D))]
      refine sum_congr rfl fun o _ => ?_
      simp only [modelInProof]
      exact_mod_cast maxLeMaxRightMap _ (· ^ 2) rfl
    have k2Impl : ∀ {T : Type} [Fintype T] (φ : X' → H → T → ℝ),
        ∑ o, ∑ u, ∑ i, φ o u i = ∑ i, ∑ o, ∑ u, φ o u i := fun φ => by
      rw [sum_comm (t := (univ : Finset X'))]
      exact sum_congr rfl fun o _ => sum_comm
    push_cast at mvPolynomialInProof
    simp only [sum_add_distrib, ← mul_sum] at mvPolynomialInProof
    rw [k2Impl, k2Impl, ← k1Impl] at mvPolynomialInProof
    simp only [Fintype.sum_option, Fintype.sum_sum_type, ← ε.sum_comp, Fintype.sum_prod_type, Equiv.symm_apply_apply,
      Option.elim, Fintype.sum_unique, ← sum_div, elimCardFinish, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul]
    simp only [Bd.valuationGrindPerm, Bool.false_eq_true, ite_false] at mvPolynomialInProof ⊢
    rw [div_add_div _ _ hG.ne' hG'.ne', mul_comm (card G : ℝ) (card G₁), ← add_div]
    gcongr ?_ / _
    linarith

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
