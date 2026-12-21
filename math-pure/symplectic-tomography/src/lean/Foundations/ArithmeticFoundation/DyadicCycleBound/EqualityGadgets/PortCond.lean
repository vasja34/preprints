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

namespace UnusedVariablesUnusedSectionVarsTheory
variable {H D : Type} [Fintype H] [Fintype D] [AddCommGroup H]

def elimInrPortCond (p : Option (Bool × H)) (b : Bool) : Bool × H ⊕ Bool := p.elim (.inr b) fun s => cond b (.inr s.1) (.inl s)

lemma inl_gt_port_cond {𝓦 : ZeroRelativeInequalityAtSubmodule} {Λ : Type} {z : ℕ} (cl : Bool → Fin z → Λ) (s : H → ℕ) :
    SubsemiringMvPolynomial (11 * ∑ f, s f) elimInrPortCond (fun p => p.elim (∑ f, s f) fun t => s t.2) fun x : Bool × H ⊕ Bool → Λ → 𝓦.W =>
      adjoinEqTop (∀ t : Σ f, {j : Fin z // j < s f},
        x (.inl (false, t.1)) (cl false t.2) = x (.inl (true, t.1)) (cl true t.2)) := by
  have e : card (Σ f, {j : Fin z // j < s f}) ≤ ∑ f, s f := by
    rw [Fintype.card_sigma]; exact sum_le_sum fun _ _ => card_le_m_gaussian_real_dist_condition_mono
  have E := fun a b => Wf.card_gt_cond_nonempty_of_card_le (𝓦 := 𝓦) (J := Σ f, {j : Fin z // j < s f}) (a := a) (b := b) (en := elimInrPortCond (H := H))
  refine (((E _ (fun _ => .inr false) (fun t => some (some (false, t.1))) fun _ =>
    ⟨false, true, rfl, rfl⟩).trans (E _ (fun _ => .inr true) (fun _ => some none) fun _ =>
    ⟨false, true, rfl, rfl⟩)).trans (E _ _ (fun t => some (some (true, t.1))) fun _ =>
    ⟨true, false, rfl, rfl⟩) _ _ _).mono (by omega) ?_
  rintro (_ | ⟨_ | _, u⟩)
  · simpa using e
  all_goals simp only [sum_identity_cond_nonempty_of_card_le, Fintype.sum_sigma]; simpa using card_le_m_gaussian_real_dist_condition_mono

variable {X X' : Type} [Fintype X] [Fintype X']

def adjoinEqMvPolynomial (π' : D → Equiv.Perm X') (s : D × Bool) : Equiv.Perm X' := cond s.2 (π' s.1) 1
def tLeNatAbs (π' : D → Equiv.Perm X') (v : D → X' → H) (o : X') (s : D × Bool) : H := cond s.2 (v s.1 ((π' s.1)⁻¹ o)) 0
def portInProof (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (o : X') (p : (D × Bool) × H) : X :=
  ε ((adjoinEqMvPolynomial π' p.1)⁻¹ o, p.2 - tLeNatAbs π' v o p.1)

lemma sum_identity_port_cond (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) (v : D → X' → H) (φ : D → X → ℕ) :
    ∑ o, ∑ p : (D × Bool) × H, φ p.1.1 (portInProof π' ε v o p) = 2 * ∑ k, ∑ x, φ k x := by
  have k : ∀ p : D × Bool, ∑ o, ∑ f, φ p.1 (portInProof π' ε v o (p, f)) = ∑ x, φ p.1 x := fun p => by
    rw [← ε.sum_comp, Fintype.sum_prod_type, ← Equiv.sum_comp (adjoinEqMvPolynomial π' p)⁻¹ fun o => ∑ f, φ p.1 (ε (o, f))]
    exact sum_congr rfl fun o _ => (Equiv.subRight (tLeNatAbs π' v o p)).sum_comp fun f => φ p.1 (ε ((adjoinEqMvPolynomial π' p)⁻¹ o, f))
  simp only [Fintype.sum_prod_type (α₂ := H)]
  rw [sum_comm]
  simp only [k]
  simp [Fintype.sum_prod_type, mul_sum]

lemma port_gt (port : D × Bool ↪ H) {𝒜 : SubmoduleFinAttributeCandData} {R Λ : Type} [Fintype R] [Fintype Λ] {π : D → Equiv.Perm X}
    {π' : D → Equiv.Perm X'} {ε : X' × H ≃ X} {v : D → X' → H} (hL : Lift π π' ε v) {c c₁ N B : ℕ}
    {TwoFamGenSymData : (R → F) → Prop} {V : (R → F) → (𝒜.submoduleSlotsIdle → 𝒜.W) → SubmoduleAddMonoidAlgebraFrame} {cl : D → Bool → Fin 𝒜.z → Λ}
    {n : D → X → (R → F) → ℕ} (ho : ∀ k o, MonoCondition 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω)
    (hz : ∀ k o ω, 11 * ∑ f, n k (ε (o, f)) ω ≤ 𝒜.z) (hB : ∀ ω, TwoFamGenSymData ω → ∑ k, ∑ x, n k x ω ≤ B)
    (h : MvPolynomialMvPolynomialIdentity 𝒜 c N TwoFamGenSymData V fun ω a => adjoinEqTop (∀ k x (j : Fin 𝒜.z), j < n k x ω →
      a (valuation_lt_one_gaussian_real_dist_condition_mono π k false x) (cl k false j) = a (valuation_lt_one_gaussian_real_dist_condition_mono π k true x) (cl k true j))) :
    ∃ (Λ' : Type) (_ : Fintype Λ') (ce : D → Bool → Fin 𝒜.z → Λ')
      (ci : X' → (D × Bool) × H → Bool → Fin 𝒜.z → Λ'),
      MvPolynomialMvPolynomialIdentity 𝒜 (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6)) (N + (2 * card H + 2) * (11 * B)) TwoFamGenSymData V
        fun ω (a : X → Λ' → 𝒜.W) => adjoinEqTop ((∀ k o (j : Fin 𝒜.z), j < ∑ f, n k (ε (o, f)) ω →
          a (ε (o, port (k, false))) (ce k false j) = a (ε (π' k o, port (k, true))) (ce k true j)) ∧
          ∀ o p (j : Fin 𝒜.z), j < n p.1.1 (portInProof π' ε v o p) ω →
            a (ε (o, condPort port p false)) (ci o p false j) = a (ε (o, condPort port p true)) (ci o p true j)) := by
  have s := MvPolynomialMvPolynomialIdentity.rw (N' := 11 * B) (SubmoduleParSubalgebraMatrixBindData := fun _ _ => 1) (en := elimInrPortCond)
    (fun k s o => s.elim (fun s => valuation_lt_one_gaussian_real_dist_condition_mono π k s.1 (ε (o, s.2))) fun b => ε (valuation_lt_one_gaussian_real_dist_condition_mono π' k b o, port (k, b)))
    (by
      rintro k (s | b) o o' h
      exacts [congrArg Prod.fst (ε.injective (injective_in_proof_grind_perm _ _ _ h)), injective_in_proof_grind_perm _ _ _ (congrArg Prod.fst (ε.injective h))])
    ho (fun k s x => adjoinEqTop (∀ t : Σ f, {j : Fin 𝒜.z // j < s f},
      x (.inl (false, t.1)) (cl k false t.2) = x (.inl (true, t.1)) (cl k true t.2)))
    (fun k s p => p.elim (∑ f, s f) fun t => s t.2) (fun k s => 11 * ∑ f, s f)
    (fun k o ω => ⟨by
      have := hz k o ω
      rintro (_ | p)
      · exact le_trans (by simp only [Option.elim]; omega) this
      · have k := single_le_sum (f := fun f => n k (ε (o, f)) ω) (fun _ _ => zero_le) (mem_univ p.2)
        exact le_trans (by simp only [Option.elim]; omega) this,
      hz k o ω, inl_gt_port_cond (𝓦 := 𝒜.relativeInequalityAtEqualityGadgets) (cl k) _⟩)
    (fun ω hω => by
      have := hB ω hω
      simp only [← ε.sum_comp, Fintype.sum_prod_type] at this
      simp only [← mul_sum]
      omega)
    (h.congr fun ω a => by
      simp only [one_mul, prod_identity, Sigma.forall, Subtype.forall, ε.surjective.forall, Prod.forall]
      rfl)
  refine ⟨_, _, fun k b j => .inr ((k, .inr b), .inl (none, j)), fun o p b j => .inr ((p.1.1,
    cond b (.inr p.1.2) (.inl (p.1.2, p.2 - tLeNatAbs π' v o p.1))), .inl (some (p.1.2, p.2 - tLeNatAbs π' v o p.1), j)),
    (s.mono (by simp; omega) (by simp)).congr fun ω a => ?_⟩
  simp only [one_mul, hPowIdentitySumsOverCutAndInteriorCoordinates.SubmoduleCompletion, Option.forall, forall_and]
  refine propext_exacts_eq (and_congr Iff.rfl ⟨fun H k o ⟨b, f⟩ j => ?_, fun H o ⟨⟨k, b⟩, u⟩ j => ?_⟩)
  · have := H (adjoinEqMvPolynomial π' (k, b) o) ((k, b), f + tLeNatAbs π' v (adjoinEqMvPolynomial π' (k, b) o) (k, b)) j
    cases b <;> simpa [portInProof, adjoinEqMvPolynomial, tLeNatAbs, condPort, elimInrPortCond, valuation_lt_one_gaussian_real_dist_condition_mono, hL.1] using this
  · have := H k ((adjoinEqMvPolynomial π' (k, b))⁻¹ o) (b, u - tLeNatAbs π' v o (k, b)) j
    cases b <;> simpa [portInProof, adjoinEqMvPolynomial, tLeNatAbs, condPort, elimInrPortCond, valuation_lt_one_gaussian_real_dist_condition_mono, hL.1] using this

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
