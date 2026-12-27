-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.InjInjectiveGt
public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.EventuallyCurryIffTendstoNhds
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.ScalarColumnImage
import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.HsNeIffTheory
open ArbitraryCatTheory
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset BinaryIndex} {j : ℕ}
  (φ : GNonnegMonoGNonnegData (MoveCarrier E))

abbrev sSupInl (φ : GNonnegMonoGNonnegData (MoveCarrier E)) (s : FilteredColumnSystem BinaryIndex ρ κ) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  φ.sSupGNonnegSSup (tendstoGtElimDistinct s I E j) (inlLocal s I E j)

theorem pderiv_eq_aeval_block_determinants {s : FilteredColumnSystem BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (cMFieldPropertiesInlLab s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (UniformDyadicSample.nonempty_of_is_pushforward hj).some), Int.cast_ne_zero.2 hi⟩

theorem value_ne_zero_padic_tensor_valuations {s : FilteredColumnSystem BinaryIndex ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : tendstoGtElimDistinct s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := pderiv_eq_aeval_block_determinants (E := E) h hj
  exact Function.ne_iff.2 ⟨inlLab s I E j r i ω, (TypeCardLeCardOfSurjOnTheory.inl_lab_identity r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem value_ne_zero_block_determinants [DecidableEq ρ] [Nonempty ρ] {s : FilteredColumnSystem BinaryIndex ρ κ} {Q : PartitionPath BinaryIndex → Prop} (hs : s.IsAdmissible Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem cast_eq {s : FilteredColumnSystem BinaryIndex ρ κ} {σ : FilteredColumnSystem BinaryIndex ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (hvImpl : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : sSupInl φ σ I j = sSupInl φ s I j := by
  rw [sSupInl, sSupInl, ← inl_eq_s_sup, ← inl_eq_s_sup]
  refine (InjInjectiveCatData.injective_inj_eq (N := cMFieldPropertiesInlLab σ I E j) (N' := cMFieldPropertiesInlLab s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (hvImpl _ _)) ?_ (pderiv_eq_aeval_block_determinants hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra hNeInProof
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 hNeInProof)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [cMFieldPropertiesInlLab, inlLab, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [cMFieldPropertiesInlLab, inlLab, inlLocal, hx, hβ]

def detGtFromBlocks (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    FilteredColumnSystem BinaryIndex (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.directSum s').x, (s.directSum s').β⟩

theorem cast_eq_inl_injective_eq {s : FilteredColumnSystem BinaryIndex ρ κ} (s' : FilteredColumnSystem BinaryIndex ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ (detGtFromBlocks s s' s.v 0) I j = sSupInl φ s I j := by
  refine cast_eq φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [detGtFromBlocks]

theorem cast_eq_inr_injective_eq (s : FilteredColumnSystem BinaryIndex ρ κ) {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ (detGtFromBlocks s s' 0 s'.v) I j = sSupInl φ s' I j := by
  refine cast_eq φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [detGtFromBlocks]

private theorem add_identity_block_determinants (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') :
    tendstoGtElimDistinct (s.directSum s') I E j = tendstoGtElimDistinct (detGtFromBlocks s s' s.v 0) I E j + tendstoGtElimDistinct (detGtFromBlocks s s' 0 s'.v) I E j := by
  funext z
  simp only [tendstoGtElimDistinct, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = inlLab (s.directSum s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [detGtFromBlocks, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem range_ne_zero {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.directSum s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_bound_block_determinants {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (sSupInl φ (s.directSum s') I j / φ.G) ≤
      Real.exp (sSupInl φ s I j / φ.G) + Real.exp (sSupInl φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then tendstoGtElimDistinct (detGtFromBlocks s s' s.v 0) I E j else tendstoGtElimDistinct (detGtFromBlocks s s' 0 s'.v) I E j
  have hT : ∑ b, T b = tendstoGtElimDistinct (s.directSum s') I E j := by simp [T, add_identity_block_determinants]
  have h := φ.exp_distinct T (inlLocal (s.directSum s') I E j) le_rfl hG (hT ▸ value_ne_zero_padic_tensor_valuations (range_ne_zero (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← cast_eq_inl_injective_eq φ s' hs hj, ← cast_eq_inr_injective_eq φ s hs' hj]
  rfl

theorem inl_eq_log {M : Type} [Fintype M] {S : Finset (MoveCarrier E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (injInjectiveGt ho m₀ (cMFieldPropertiesInlLab s I E j)).val φ (.inl false) (fun a => inlLocal s I E j (.inl false) a.1) =
      sSupInl φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (log_identity_inj_injective_gt φ ho m₀ (pderiv_eq_aeval_block_determinants hs hj) _).trans (congrArg (· + _) (inl_eq_s_sup φ s))

theorem univ_identity_block_determinants {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ (s.directSum s) I j = sSupInl φ s I j + φ.g univ * Real.log 2 := by
  have h := inl_eq_log φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, sSupInl, ← inl_eq_s_sup]
  refine (InjInjectiveCatData.injective_inj_eq (N := cMFieldPropertiesInlLab (s.directSum s) I E j) (N' := injInjectiveGt (mem_univ _) false (cMFieldPropertiesInlLab s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((pderiv_eq_aeval_block_determinants hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [injInjectiveGt, cMFieldPropertiesInlLab, inlLab, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def inlInrBlockDeterminants : MoveCarrier E → MoveCarrierLocal (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem inl_inr_sum_sum_type_le (s : FilteredColumnSystem BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (hs : (s.directSum s').v ≠ 0) (hj : #I ≤ j) :
    sSupInl φ (s.directSum s') I j ≤ sSupInl φ (s.blockUpperTriangular u s') I j := by
  refine s_sup_bound_inj_injective_gt φ inlInrBlockDeterminants 1 (fun x hx => ?_) (fun x => ?_) (value_ne_zero_padic_tensor_valuations hs hj) _
  · obtain ⟨r, i, ω, rfl, hvImpl⟩ := TypeCardLeCardOfSurjOnTheory.z_eq_inl_lab hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, inlInrBlockDeterminants, inlLab, FilteredColumnSystem.blockUpperTriangular] at hvImpl ⊢
  by_cases hx : ∃ r i ω, x = inlLab (s.directSum s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [TypeCardLeCardOfSurjOnTheory.inl_lab_identity, show tendstoGtElimDistinct (s.blockUpperTriangular u s') I E j (inlLab (s.directSum s') I E j r i ω) = _ from
      TypeCardLeCardOfSurjOnTheory.inl_lab_identity r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, inlInrBlockDeterminants, inlLab, FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular]
  · have h0 (w : Matrix ρ κ' ℤ) : tendstoGtElimDistinct (s.blockUpperTriangular w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := TypeCardLeCardOfSurjOnTheory.z_eq_inl_lab h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end ArithmeticProofFramework.FlatRealization.HsNeIffTheory
