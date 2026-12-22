-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.BlockDeterminants
public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.InlInrIdentity
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}
  (φ : GNonnegMonoGNonnegData (MoveCarrier E))

open Classical in
private def inlInrHaCastNeZeroEq (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    MoveCarrier E → MoveCarrierLocal ρ' κ' I j → MoveCarrierLocal ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem inl_inr_eq_inl_lab {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : UniformDyadicSample I j) (m : κ')
    (x : MoveCarrier E → MoveCarrierLocal ρ' κ' I j) :
    ∏ v, inlInrHaCastNeZeroEq p q v (x v) (inlLab s I E j r i ω v, if v ∈ algebraMapIdentity E then m else m₀) =
      ∑ r', if x = inlLab s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : inlInrHaCastNeZeroEq p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.lab ⊥), m) =
      if x (.inl false) = (.inl m, ω.lab ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [inlLab, algebraMapIdentity, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = inlLab s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    rw [sum_eq_single_of_mem r' (mem_univ _)]
    · simp [Fintype.prod_sum_type, inlLab, algebraMapIdentity, inlInrHaCastNeZeroEq, hq i m h0]
    · intro u _ hu
      apply ite_eq_right
      intro e
      exact hu (TypeCardLeCardOfSurjOnTheory.injective_gt_inl_lab e).1.symm
  · rw [sum_eq_zero]
    swap
    · intro u _
      apply ite_eq_right
      exact fun e => hx ⟨u, e⟩
    by_contra hNeInProof
    have h := fun v => prod_ne_zero_iff.1 hNeInProof v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.lab ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', inlLab, inlInrHaCastNeZeroEq] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [inlLab, algebraMapIdentity, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [inlLab, algebraMapIdentity, inlInrHaCastNeZeroEq, hq i m h0] using h (.inr a)

theorem log_bound_ha_cast_ne_zero_eq {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hvImpl : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ s' I j ≤ sSupInl φ s I j + φ.g (algebraMapIdentity E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := pderiv_eq_aeval_block_determinants (E := E) hs' hj
  rw [← inl_eq_log φ inl_membership_algebra_map_identity m₀ hs hj, sSupInl, ← inl_eq_s_sup]
  refine mul_sum_mul_ite_le (N := injInjectiveGt inl_membership_algebra_map_identity m₀ (cMFieldPropertiesInlLab s I E j)) (N' := cMFieldPropertiesInlLab s' I E j) φ _ (inlInrHaCastNeZeroEq p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (pderiv_eq_aeval_block_determinants hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (inl_inr_eq_inl_lab p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [cMFieldPropertiesInlLab]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [hvImpl, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [cMFieldPropertiesInlLab, injInjectiveGt, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (ioiLogUniv · I j) h3).le

private theorem univ_identity_move_comap_submodule {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem move_identity_move_comap_submodule {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) (x : PartitionPath BinaryIndex) :
    ioiLogUniv (x.move g) I j = ioiLogUniv x I j := by
  obtain ⟨e, he⟩ := elim_inr_iff_lab hg j
  simp only [ioiLogUniv, logUnivUniformDyadicSamples, PartitionPath.move, univ_identity_move_comap_submodule e (he _)]

theorem move_identity_ha_cast_ne_zero_eq (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ ((s.mapLabels (PartitionPath.move g)).directSum s') I j = sSupInl φ (s.directSum s') I j := by
  have := UniformDyadicSample.nonempty_of_is_pushforward hj
  obtain ⟨e, he⟩ := elim_inr_iff_lab hg j
  have hNeInProof : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cMFieldPropertiesInlLab s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => pderiv_eq_aeval_block_determinants h hj
  rw [sSupInl, sSupInl, s_sup_eq_inl φ s s' hj hNeInProof, s_sup_eq_inl φ (s.mapLabels _) s' hj hNeInProof]
  simp only [FilteredColumnSystem.mapLabels, move_identity_move_comap_submodule hg]
  refine (RealDepData.matrix_dep_identity _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section scaleAndShiftColumn
variable [DecidableEq κ] (s : FilteredColumnSystem BinaryIndex ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem inl_identity_ha_cast_ne_zero_eq (z : MoveCarrier E → MoveCarrierLocal ρ κ I j) :
    tendstoGtElimDistinct (s.scaleAndShiftColumn i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * tendstoGtElimDistinct s I E j z := by
  simp only [tendstoGtElimDistinct, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = inlLab s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [FilteredColumnSystem.scaleAndShiftColumn, inlLab, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem inl_inr_identity_ha_cast_ne_zero_eq (n : ℕ) (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    moveCarrier (s.scaleAndShiftColumn i a c) I E j n τ = (a : ℚ) ^ inlInrCard τ i • moveCarrier s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, logLeFinrank (fun a : MoveCarrierLocal ρ κ I j => a.1) (z v) = τ v
  · rw [moveCarrier, moveCarrier, ite_eq_left_eq _ _ hz, ite_eq_left_eq _ _ hz, inlInrCard, ← hz]
    simp only [tensorPower, inl_identity_ha_cast_ne_zero_eq, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, logLeFinrank]
    congr
  · rw [moveCarrier, moveCarrier, value_eq_zero_matrix _ _ hz, value_eq_zero_matrix _ _ hz, mul_zero]

private theorem inl_inl_inr_ha_cast_ne_zero_eq (τ : MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInlInr (s.scaleAndShiftColumn i a c) I E j) τ =
      gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInlInr s I E j) τ + c * inlInrCard τ i := by
  have h (i' : κ) : (s.scaleAndShiftColumn i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [FilteredColumnSystem.scaleAndShiftColumn, hi]
  have hx : (s.scaleAndShiftColumn i a c).x = s.x := rfl
  simp [gNonneg, Fintype.sum_sum_type, inlInlInr, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem ha_cast_ne_zero_eq (ha : a ≠ 0)
    (h : ∀ {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.scaleAndShiftColumn i a 1).v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ (s.scaleAndShiftColumn i a 1) I j = sSupInl φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hNeInProof (n τ) : moveCarrier (s.scaleAndShiftColumn i a 1) I E j n τ ≠ 0 ↔ moveCarrier s I E j n τ ≠ 0 := by
    rw [inl_inr_identity_ha_cast_ne_zero_eq, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have hvalImpl (n τ) (hτ : moveCarrier s I E j n τ ≠ 0) :
      φ.val (moveCarrier (s.scaleAndShiftColumn i a 1) I E j n τ) + gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInlInr (s.scaleAndShiftColumn i a 1) I E j) τ =
        φ.val (moveCarrier s I E j n τ) + gNonneg (Λ := fun _ => κ ⊕ ρ) (inlInlInr s I E j) τ := by
    rw [inl_inr_identity_ha_cast_ne_zero_eq, inl_inl_inr_ha_cast_ne_zero_eq, pow_eq_sub φ ha' h hτ]
    ring
  rw [sSupInl, sSupInl, inl_identity_inl_inr_identity, inl_identity_inl_inr_identity]
  exact le_antisymm
    (s_sup_le_b φ _ _ _ _ (value_ne_zero_padic_tensor_valuations hs' hj) fun n τ hτ =>
      ⟨(hNeInProof n τ).1 hτ, (hvalImpl n τ ((hNeInProof n τ).1 hτ)).le⟩)
    (s_sup_le_b φ _ _ _ _ (value_ne_zero_padic_tensor_valuations hs hj) fun n τ hτ => ⟨(hNeInProof n τ).2 hτ, (hvalImpl n τ hτ).ge⟩)

end scaleAndShiftColumn
end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
