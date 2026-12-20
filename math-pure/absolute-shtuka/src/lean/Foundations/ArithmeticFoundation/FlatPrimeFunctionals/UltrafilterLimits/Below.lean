-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.SValid

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {J : ColumnFunctional BinaryIndex} {W : ℝ}

def BelowInProof [Fintype ρ] [Fintype κ] (J : ColumnFunctional BinaryIndex) (W : ℝ) (s : FilteredColumnSystem BinaryIndex ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, IsShiftSubgradient J s sh → IsRowAllocation s.v sh w → r + logWeightPlusEntropy s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem inl_gt_ultrafilter_limits (h : IsRowAllocation (s.directSum s').v sh w) : IsRowAllocation s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i hvImpl := h.supp (.inl j) (.inl i) hvImpl
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem inr_gt_ultrafilter_limits (h : IsRowAllocation (s.directSum s').v sh w) : IsRowAllocation s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i hvImpl := h.supp (.inr j) (.inr i) hvImpl
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem to_blocks_identity_below (h : IsRowAllocation (s.directSum s').v sh w) :
    logWeightPlusEntropy (s.directSum s').v w = logWeightPlusEntropy s.v w.toBlocks₁₁ + logWeightPlusEntropy s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [logWeightPlusEntropy, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (haddImpl : IsAdmissibleLocalCondition I E J) (hs : s.IsAdmissible (LocalImpl I E))
  (hs' : s'.IsAdmissible (LocalImpl I E))
include haddImpl hs hs'

theorem inl_gt_below (h : IsShiftSubgradient J (s.directSum s') sh) : IsShiftSubgradient J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.directSum s').withShifts (Sum.elim β s'.β)) = J (s.withShifts β) + J s' := haddImpl (s.withShifts β) s' hs hs'
  have h₃ : J (s.directSum s') = J s + J s' := haddImpl s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem inr_gt_below (h : IsShiftSubgradient J (s.directSum s') sh) : IsShiftSubgradient J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.directSum s').withShifts (Sum.elim s.β β)) = J s + J (s'.withShifts β) := haddImpl s (s'.withShifts β) hs hs'
  have h₃ : J (s.directSum s') = J s + J s' := haddImpl s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem BelowInProof.mpr_in_proof {r r' : ℝ} (h : BelowInProof J W s r) (h' : BelowInProof J W s' r') : BelowInProof J W (s.directSum s') (r + r') := by
  intro sh w hsh hw
  have h₁ := h _ _ (inl_gt_below haddImpl hs hs' hsh) (inl_gt_ultrafilter_limits hw)
  have h₂ := h' _ _ (inr_gt_below haddImpl hs hs' hsh) (inr_gt_ultrafilter_limits hw)
  rw [to_blocks_identity_below hw, haddImpl s s' hs hs']
  linarith

end sum

theorem matrix_eq_zero_below [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : IsRowAllocation (1 : Matrix ρ ρ ℤ) sh w) : logWeightPlusEntropy (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i hNeInProof => h.supp j i (Matrix.one_apply_ne hNeInProof.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ hNeInProof => off i i' hNeInProof) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem below_witt_vector [Fintype ρ] [DecidableEq ρ] (hdiag : LocalWittVectorCondition I E J) {x : ρ → PartitionPath BinaryIndex}
    (hx : ∀ j, LocalImpl I E (x j)) (β : ρ → ℝ) : BelowInProof J W (FilteredColumnSystem.identitySystem x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : logWeightPlusEntropy (FilteredColumnSystem.identitySystem x β).v w = 0 := matrix_eq_zero_below hw
  rw [this, hdiag x β hx, add_zero]

theorem r_le_log {P : Finset ℕ} {Δ : ℕ → ColumnFunctional BinaryIndex} : IsAdmissibleLocalConditionUltrafilterFlat I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ), s.IsAdmissible (LocalImpl I E) →
      ∀ r, BelowInProof J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, hsh, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w hsh hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hNeInProof
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w hsh hw => by
      have hlt := not_le.1 fun hle => hNeInProof ⟨sh, w, hsh, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def addSubmonoidBelow (haddImpl : IsAdmissibleLocalCondition I E J) (hdiag : LocalWittVectorCondition I E J) (W : ℝ) : AddSubmonoid (MvPolynomialSubringCondition I E × ℝ) where
  carrier := {x | ∃ a : MatrixValidIsAdmissibleSData I E, x.1 = idealInclusion a.valid ∧ BelowInProof J W a.s x.2}
  zero_mem' := ⟨⟨is_admissible_in_proof_s_valid⟩, rfl, by
    simpa [aevalEqZeroSValid] using below_witt_vector (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨is_admissible_in_proof_lim_valid a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, ideal_inclusion_identity_s_valid], h.mpr_in_proof haddImpl a.valid b.valid h'⟩

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
