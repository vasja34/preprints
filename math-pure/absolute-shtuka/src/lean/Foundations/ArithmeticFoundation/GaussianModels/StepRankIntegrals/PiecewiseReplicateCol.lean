-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics and Lean 4.37 compatibility.
module

public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.SubUZero
public import ArithmeticFoundation.GaussianModels.StepRankIntegrals.IntegrableOnIoi

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
  {ρ κ ρ' κ' : Type}

namespace FilteredColumnSystem
def subInProof [DecidableEq ρ] (s : FilteredColumnSystem N ρ κ) (φ : ℝ) : FilteredColumnSystem N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => PartitionPath.zero, Sum.elim s.β fun _ => -φ⟩
def starIdentity (x : PartitionPath N) (β : ℝ) (x' : PartitionPath N) (β' : ℝ) : FilteredColumnSystem N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem is_admissible_in_proof_piecewise_replicate_col [DecidableEq ρ] {s : FilteredColumnSystem N ρ κ} (hz : Q PartitionPath.zero) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.subInProof φ).IsAdmissible Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [subInProof, Matrix.one_apply]⟩⟩
theorem star_identity_is_admissible {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (starIdentity x β x' β').IsAdmissible Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem is_admissible_in_proof [DecidableEq ρ] {x : ρ → PartitionPath N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (identitySystem x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [identitySystem, Matrix.one_apply]⟩⟩
theorem IsAdmissible.mpr_in_proof [DecidableEq ρ] [DecidableEq ρ'] {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsAdmissible Q)
    (h' : s'.IsAdmissible Q) : (s.directSum s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [FilteredColumnSystem.directSum, blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [FilteredColumnSystem.directSum, blockUpperTriangular, hi]⟩
theorem IsAdmissible.elim_eq_matrix [DecidableEq ρ] [DecidableEq ρ'] {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (h : s.IsAdmissible Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.blockUpperTriangular u s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [FilteredColumnSystem.blockUpperTriangular, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [FilteredColumnSystem.blockUpperTriangular, hi, hi']⟩
end FilteredColumnSystem

namespace ColumnFunctionalAxioms
variable (h : ColumnFunctionalAxioms Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem mono_sel_le {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (hvImpl : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (selImpl ℤ e) (selImpl ℤ e.symm) (selImpl ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [sel_identity, e.symm_comp_self, one_identity_matrix_action_and_direct_sum]
  · rw [sel_identity, e.self_comp_symm, one_identity_matrix_action_and_direct_sum]
  · classical
    ext j i
    simp [Matrix.mul_apply, selImpl, hvImpl]
  · obtain rfl : i = c i' := by simpa [selImpl] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem le_antisymm_hs_eq {s : FilteredColumnSystem N ρ κ} {s' : FilteredColumnSystem N ρ' κ'} (hs : s.IsAdmissible Q) (hs' : s'.IsAdmissible Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (hvImpl : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.mono_sel_le hs hs' e c hvImpl hx fun i => (hβ i).le)
    (h.mono_sel_le hs' hs e.symm c.symm (by simp [hvImpl]) (by simp [hx]) (by simp [hβ]))

theorem star_identity_eq_add {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (FilteredColumnSystem.starIdentity x β x' β') = f (FilteredColumnSystem.twoColumnTest x x' (β' - β)) + β := by
  have e := h.raise (FilteredColumnSystem.starIdentity x 0 x' (β' - β)) β (FilteredColumnSystem.star_identity_is_admissible hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [FilteredColumnSystem.starIdentity, FilteredColumnSystem.withShifts]
  congr 2
  funext b
  cases b <;> simp

theorem star_identity_identity {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (FilteredColumnSystem.starIdentity x β x' β') = f (FilteredColumnSystem.starIdentity x' β' x β) :=
  h.le_antisymm_hs_eq (FilteredColumnSystem.star_identity_is_admissible hx' hx _ _) (FilteredColumnSystem.star_identity_is_admissible hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem star_identity_identity_piecewise_replicate_col {x : PartitionPath N} (hx : Q x) (β : ℝ) : f (FilteredColumnSystem.starIdentity x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := FilteredColumnSystem.is_admissible_in_proof (fun _ : Unit => hx) fun _ => β
  have ht := FilteredColumnSystem.star_identity_is_admissible hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.mono_sel_le hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.mono_sel_le ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem update_le_star_identity {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q) [DecidableEq κ] (i : κ) {x' : PartitionPath N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (FilteredColumnSystem.starIdentity (s.x i) (s.β i) x' β') := by
  let a : FilteredColumnSystem N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.IsAdmissible Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : FilteredColumnSystem N Unit Unit := FilteredColumnSystem.identitySystem (fun _ => s.x i) fun _ => s.β i
  have hd : d.IsAdmissible Q := FilteredColumnSystem.is_admissible_in_proof (fun _ => hs.1 i) _
  have ht := FilteredColumnSystem.star_identity_is_admissible (hs.1 i) hx' (s.β i) β'
  have hb : (d.blockUpperTriangular (fromCols 0 1) a).IsAdmissible Q :=
    hd.elim_eq_matrix hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.mono_sel_le ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.triangular d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.blockUpperTriangular (fromCols 0 1) a) ≤ f ((FilteredColumnSystem.starIdentity (s.x i) (s.β i) x' β').directSum s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.mpr_in_proof hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.directSum, FilteredColumnSystem.starIdentity, d, a, FilteredColumnSystem.identitySystem, Matrix.mul_apply, Matrix.one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.directSum, FilteredColumnSystem.starIdentity, d, a, FilteredColumnSystem.identitySystem, Matrix.one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem star_identity_bound {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q) {x' : κ → PartitionPath N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (FilteredColumnSystem.starIdentity (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (FilteredColumnSystem.starIdentity (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : FilteredColumnSystem N ρ κ).IsAdmissible Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.update_le_star_identity hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem is_admissible_refl_le {s : FilteredColumnSystem N ρ κ} (hz : Q PartitionPath.zero) (hs : s.IsAdmissible Q) (φ : ℝ) : f s ≤ f (s.subInProof φ) :=
  h.mono_sel_le (FilteredColumnSystem.is_admissible_in_proof_piecewise_replicate_col hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end ColumnFunctionalAxioms

section Model
variable [DecidableEq N] (hQ : PlusAevalIffScaleMoveAddData Q)
include hQ

theorem PlusAevalIffScaleMoveAddData.sub_le_norm (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x PartitionPath.zero ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ ∧
      f (FilteredColumnSystem.twoColumnTest PartitionPath.zero x ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : PartitionPath.entropyProfileDist I PartitionPath.zero x = PartitionPath.entropyProfileDist I x PartitionPath.zero := by simp only [PartitionPath.entropyProfileDist, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.aeval_iff_partition_path_norm
  have h₂ := hp I _ x ϑ hQ.zero hx hI.aeval_iff_partition_path_norm.symm
  rw [e] at h₂
  rw [hI.valuation_bound_eq_norm] at h₁ h₂
  constructor <;> linarith

variable (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f)
include h hf
omit hQ in
theorem BGtIsAdmissibleSubData.exp_bound_piecewise_replicate_col (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : PartitionPath.OnCommonChain I x x') :
    f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ :=
  (hf.le _ (FilteredColumnSystem.star_identity_is_admissible hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem BGtIsAdmissibleSubData.sub_le_norm {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (FilteredColumnSystem.twoColumnTest x PartitionPath.zero ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ ∧
      f (FilteredColumnSystem.twoColumnTest PartitionPath.zero x ϑ) - ϑ ≤ gaussianPositivePart x.norm ϑ := hQ.sub_le_norm (hf.exp_bound_piecewise_replicate_col h) hx ϑ

theorem BGtIsAdmissibleSubData.tendsto_gt_at_top_piecewise_replicate_col [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem N ρ κ} (hs : s.IsAdmissible Q) :
    Tendsto (fun φ => f (s.subInProof φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.IsAdmissible Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : FilteredColumnSystem N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.IsAdmissible Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.b_gt.mono_sel_le hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, Matrix.one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.subInProof φ) ≤ f s + ∑ j, gaussianPositivePart (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.b_gt.star_identity_bound hd (FilteredColumnSystem.is_admissible_in_proof_piecewise_replicate_col hQ.zero hs.1 φ).1 (s.subInProof φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, FilteredColumnSystem.subInProof, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.b_gt.star_identity_identity_piecewise_replicate_col (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.sub_le_norm hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.b_gt.star_identity_identity (hs.1 _) hQ.zero, hf.b_gt.star_identity_eq_add hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.b_gt.is_admissible_refl_le hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendsto_at_top_integrable_on_ioi (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end ArithmeticProofFramework
