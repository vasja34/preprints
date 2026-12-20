-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N} {ρ κ ρ' κ' : Type}

structure MemFromBlocksData (Q : PartitionPath N → Prop) where
  x : PartitionPath N
  mem : Q x
  β : ℝ

namespace MemFromBlocksData
instance : Preorder (MemFromBlocksData Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def mv_polynomial_polynomial_steps_closed (ϑ : ℝ) (l : MemFromBlocksData Q) : MemFromBlocksData Q := ⟨l.x, l.mem, l.β + ϑ⟩
def linearIndependentEqInl (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : FilteredColumnSystem N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def uNeFinrank (f : ColumnFunctional N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : ℝ :=
  f ((linearIndependentEqInl v l).subInProof φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem card_identity_aeval_iff_monotone [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ v l = f ((linearIndependentEqInl v l).subInProof φ) + Fintype.card ρ * φ := by
  unfold uNeFinrank
  congr!

variable (hz : Q PartitionPath.zero) (h : ColumnFunctionalAxioms Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem is_admissible_in_proof_piecewise_replicate_col [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : ((linearIndependentEqInl v l).subInProof φ).IsAdmissible Q :=
  FilteredColumnSystem.is_admissible_in_proof_piecewise_replicate_col hz (fun i => (l i).mem) φ
include h

theorem witt_vector_eq_card [DecidableEq ρ] (φ : ℝ) :
    f (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem value_eq_zero_aeval_iff_monotone (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) : uNeFinrank f φ v l = 0 := by
  classical
  have hd : (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ).IsAdmissible Q := FilteredColumnSystem.is_admissible_in_proof (fun _ => hz) _
  rw [card_identity_aeval_iff_monotone, ← h.le_antisymm_hs_eq (is_admissible_in_proof_piecewise_replicate_col hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, witt_vector_eq_card hz h, neg_add_cancel]

theorem matrix_eq_card_aeval_iff_monotone {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mv_polynomial_polynomial_steps_closed (-φ) ⟨PartitionPath.zero, hz, 0⟩) =
      uNeFinrank f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, le_antisymm
    (h.mono_sel_le (is_admissible_in_proof_piecewise_replicate_col hz φ v l) (is_admissible_in_proof_piecewise_replicate_col hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.mono_sel_le (is_admissible_in_proof_piecewise_replicate_col hz φ' _ _) (is_admissible_in_proof_piecewise_replicate_col hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, mv_polynomial_polynomial_steps_closed, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, mv_polynomial_polynomial_steps_closed]

theorem sub_identity_aeval_iff_monotone (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f (φ - ϑ) v (fun i => mv_polynomial_polynomial_steps_closed ϑ (l i)) = uNeFinrank f φ v l := by
  classical
  have e : (linearIndependentEqInl v fun i => mv_polynomial_polynomial_steps_closed ϑ (l i)).subInProof (φ - ϑ) =
      ((linearIndependentEqInl v l).subInProof φ).withShifts fun i => ((linearIndependentEqInl v l).subInProof φ).β i + ϑ := by
    simp only [FilteredColumnSystem.subInProof, FilteredColumnSystem.withShifts, linearIndependentEqInl, mv_polynomial_polynomial_steps_closed]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, e, h.raise _ _ (is_admissible_in_proof_piecewise_replicate_col hz φ v l)]
  ring

theorem from_cols_identity_aeval_iff_monotone [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MemFromBlocksData Q) :
    (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)).IsAdmissible Q ∧
    f ((linearIndependentEqInl (fromBlocks v w 0 v') (Sum.elim l l')).subInProof φ) =
      f (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)) := by
  have hb : (((linearIndependentEqInl v l).subInProof φ).blockUpperTriangular (fromCols w 0) ((linearIndependentEqInl v' l').subInProof φ)).IsAdmissible Q :=
    (is_admissible_in_proof_piecewise_replicate_col hz φ v l).elim_eq_matrix (is_admissible_in_proof_piecewise_replicate_col hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [FilteredColumnSystem.subInProof, Matrix.one_apply], fun _ => rfl⟩
  refine ⟨hb, h.le_antisymm_hs_eq hb (is_admissible_in_proof_piecewise_replicate_col hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [FilteredColumnSystem.subInProof, FilteredColumnSystem.blockUpperTriangular, linearIndependentEqInl, Matrix.one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem matrix_eq_add_aeval_iff_monotone (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → MemFromBlocksData Q) :
    uNeFinrank f φ (fromBlocks v 0 0 v') (Sum.elim l l') = uNeFinrank f φ v l + uNeFinrank f φ v' l' := by
  classical
  have e := h.add _ _ (is_admissible_in_proof_piecewise_replicate_col hz φ v l) (is_admissible_in_proof_piecewise_replicate_col hz φ v' l')
  rw [card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, (from_cols_identity_aeval_iff_monotone hz h φ v l 0 v' l').2, fromCols_zero, ← FilteredColumnSystem.directSum, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem add_le_matrix_aeval_iff_monotone (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → MemFromBlocksData Q) : uNeFinrank f φ v l + uNeFinrank f φ v' l' ≤ uNeFinrank f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := from_cols_identity_aeval_iff_monotone hz h φ v l w v' l'
  have := h.triangular _ _ _ (is_admissible_in_proof_piecewise_replicate_col hz φ v l) (is_admissible_in_proof_piecewise_replicate_col hz φ v' l') hb
  rw [h.add _ _ (is_admissible_in_proof_piecewise_replicate_col hz φ v l) (is_admissible_in_proof_piecewise_replicate_col hz φ v' l')] at this
  rw [card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem mul_bound_in_proof_step_rank_integrals (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) (q : Matrix κ κ' ℤ) (l' : κ' → MemFromBlocksData Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : uNeFinrank f φ (v * q) l' ≤ uNeFinrank f φ v l := by
  classical
  rw [card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (is_admissible_in_proof_piecewise_replicate_col hz φ v l) (is_admissible_in_proof_piecewise_replicate_col hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [FilteredColumnSystem.subInProof, linearIndependentEqInl, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem mul_bound_in_proof_aeval_iff_monotone (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q) :
    uNeFinrank f φ (p * v) l ≤ uNeFinrank f φ v l := by
  classical
  have hd : (FilteredColumnSystem.identitySystem (fun _ : ρ => PartitionPath.zero) fun _ => -φ).IsAdmissible Q := FilteredColumnSystem.is_admissible_in_proof (fun _ => hz) _
  have hd' : (FilteredColumnSystem.identitySystem (fun _ : ρ' => PartitionPath.zero) fun _ => -φ).IsAdmissible Q := FilteredColumnSystem.is_admissible_in_proof (fun _ => hz) _
  have hb := hd.elim_eq_matrix (u := fromCols v 0) (is_admissible_in_proof_piecewise_replicate_col hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [FilteredColumnSystem.subInProof, Matrix.one_apply], fun _ => rfl⟩
  have h₁ := h.triangular _ _ _ hd (is_admissible_in_proof_piecewise_replicate_col hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((is_admissible_in_proof_piecewise_replicate_col hz φ v l).mpr_in_proof hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.directSum, FilteredColumnSystem.identitySystem, FilteredColumnSystem.subInProof, linearIndependentEqInl, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.directSum, FilteredColumnSystem.identitySystem, FilteredColumnSystem.subInProof, linearIndependentEqInl, Matrix.one_apply])
  rw [h.add _ _ hd (is_admissible_in_proof_piecewise_replicate_col hz φ _ l), witt_vector_eq_card hz h] at h₁
  rw [h.add _ _ (is_admissible_in_proof_piecewise_replicate_col hz φ v l) hd', witt_vector_eq_card hz h] at h₂
  rw [card_identity_aeval_iff_monotone, card_identity_aeval_iff_monotone]
  linarith

theorem rank_eq_one (φ : ℝ) (l : MemFromBlocksData Q) :
    uNeFinrank f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (FilteredColumnSystem.twoColumnTest l.x PartitionPath.zero (-φ - l.β)) - (-φ - l.β) := by
  rw [card_identity_aeval_iff_monotone, ← h.le_antisymm_hs_eq (is_admissible_in_proof_piecewise_replicate_col hz φ _ fun _ => l) (FilteredColumnSystem.star_identity_is_admissible l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.star_identity_eq_add l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end MemFromBlocksData

theorem ColumnFunctionalAxioms.diag_hx_le (h : ColumnFunctionalAxioms Q f) {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (FilteredColumnSystem.twoColumnTest x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.mono_sel_le (FilteredColumnSystem.star_identity_is_admissible hx hx' 0 ϑ) (FilteredColumnSystem.is_admissible_in_proof (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem BGtIsAdmissibleSubData.tendsto_gt_at_bot (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) (l : MemFromBlocksData Q) :
    Tendsto (fun φ => MemFromBlocksData.uNeFinrank f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (MemFromBlocksData.rank_eq_one hQ.zero hf.b_gt φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.b_gt.diag_hx_le l.mem hQ.zero _))
    (fun φ => (hf.sub_le_norm hQ h l.mem _).1) ((tendsto_at_top_integrable_on_ioi _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def BGtIsAdmissibleSubData.aevalIffMonotone (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) : PreorderMonotoneMonotoneShiftData (MemFromBlocksData Q) where
  o := ⟨PartitionPath.zero, hQ.zero, 0⟩
  sh := MemFromBlocksData.mv_polynomial_polynomial_steps_closed
  monotoneShiftPreorder _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  addBoundIsomRelIdentity _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  l_bound _ := ⟨rfl, (add_zero _).le⟩
  lBoundIsomRelIdentity _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := MemFromBlocksData.uNeFinrank f
  value_eq_zero_aeval_iff_monotone φ := MemFromBlocksData.value_eq_zero_aeval_iff_monotone hQ.zero hf.b_gt φ
  matrix_eq_card_aeval_iff_monotone _ _ hφ := MemFromBlocksData.matrix_eq_card_aeval_iff_monotone hQ.zero hf.b_gt hφ
  sub_identity_aeval_iff_monotone φ ϑ := MemFromBlocksData.sub_identity_aeval_iff_monotone hQ.zero hf.b_gt φ ϑ
  matrix_eq_add_aeval_iff_monotone φ := MemFromBlocksData.matrix_eq_add_aeval_iff_monotone hQ.zero hf.b_gt φ
  mul_bound_in_proof_step_rank_integrals φ := MemFromBlocksData.mul_bound_in_proof_step_rank_integrals hQ.zero hf.b_gt φ
  mul_bound_in_proof_aeval_iff_monotone φ := MemFromBlocksData.mul_bound_in_proof_aeval_iff_monotone hQ.zero hf.b_gt φ
  add_le_matrix_aeval_iff_monotone φ := MemFromBlocksData.add_le_matrix_aeval_iff_monotone hQ.zero hf.b_gt φ
  tendsto_gt_at_bot := hf.tendsto_gt_at_bot hQ h

end ArithmeticProofFramework
