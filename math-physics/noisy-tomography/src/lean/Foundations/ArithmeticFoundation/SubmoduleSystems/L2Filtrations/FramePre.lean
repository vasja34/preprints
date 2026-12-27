-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.JointRankMeasure
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.CoeffCondition
public import ArithmeticFoundation.SubmoduleSystems.L2Filtrations.DisjointUnion

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
variable {L : Type*} [CompleteRankLattice L]

theorem deg_identity_frame_pre {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : L2Filtration L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integratedDegree deg z = ∫ a, univFilterDisjointUnion (fun D => deg (F D)) f a := by
  have e : univFilterDisjointUnion (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [univFilterDisjointUnion, step, top]
  have int := integrable_univ_filter (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact ioi_eq_integral int

section TendstoFinsetSumCondition
variable {x y : L2Filtration L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def framePre (x y : L2Filtration L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem step_le_frame_pre {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ framePre x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem frame_pre_identity_l2_filtrations (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    framePre x y β γ (D ∪ E) = framePre x y β γ D ⊔ framePre x y β γ E := Finset.sup_union

theorem frame_pre_identity_frame_pre (hx : CoeffCondition x β) (hy : CoeffCondition y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    framePre x y β γ (D ∩ E) = framePre x y β γ D ⊓ framePre x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((sup_identity_directed_partial_sups (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => step_le_frame_pre (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem frame_pre_eq_top_frame_pre (hx : CoeffCondition x β) (hy : CoeffCondition y γ) : framePre x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using step_le_frame_pre (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem step_eq_frame_pre_coeff_condition (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (a : ℝ) :
    x.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (step_le_frame_pre (p := (i, 0)) (by simpa using hi))

theorem step_eq_frame_pre_frame_pre (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (a : ℝ) :
    y.step a = framePre x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (step_le_frame_pre (p := (0, j)) (by simpa using hj))

theorem step_eq_frame_pre_l2_filtrations (fin : (range x.step).Finite) (hx : CoeffCondition x β) (hy : CoeffCondition y γ) (c : ℝ) :
    (convolution x y).step c = framePre x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [step_identity_coeff_condition fin, hx.step_eq_univ]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ step_le_frame_pre (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem frame_pre_mem_s {S : Sublattice L} (hx : CoeffCondition x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : framePre x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.number_field_eq_one
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end TendstoFinsetSumCondition

theorem deg_bound_in_proof_frame_pre (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : L2Filtration L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (convolution x y) := by
  obtain ⟨n, β, hβ⟩ := strict_mono_eq_univ hx
  obtain ⟨m, γ, hγ⟩ := strict_mono_eq_univ hy
  have bot : deg (framePre x y β γ ∅) = 0 := h0
  rw [deg_identity_frame_pre bot (frame_pre_eq_top_frame_pre hβ hγ) (step_eq_frame_pre_coeff_condition hβ hγ), deg_identity_frame_pre bot (frame_pre_eq_top_frame_pre hβ hγ) (step_eq_frame_pre_frame_pre hβ hγ),
    deg_identity_frame_pre bot (frame_pre_eq_top_frame_pre hβ hγ) (step_eq_frame_pre_l2_filtrations hx hβ hγ)]
  refine univ_filter_bound bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [frame_pre_identity_l2_filtrations, frame_pre_identity_frame_pre hβ hγ hD hE]
    exact sup _ (frame_pre_mem_s hβ hxS hyS D) _ (frame_pre_mem_s hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end ArithmeticProofFramework.L2Filtration.IsUpperSetMeasurableSndTheory
