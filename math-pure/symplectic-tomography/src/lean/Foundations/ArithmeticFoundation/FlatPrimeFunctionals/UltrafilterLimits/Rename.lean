-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.SValid
import ArithmeticFoundation.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
open AddSubmonoidBddBelowTheory

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset BinaryIndex} {E : ι → Finset ℝ}

variable (U I E) in
structure NamesFilterLevelsValidData : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace NamesFilterLevelsValidData
variable (ex : NamesFilterLevelsValidData U I E)
include ex

theorem filter_local {x : PartitionPath BinaryIndex} (hx : x.IsNonnegativeFiltration) : ∀ᶠ a in (U : Filter ι), LocalImpl (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_elim_inr_matrix hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, ElimCondition.mono_finite hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) :
    ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)) :=
  (eventually_all.2 fun i => ex.filter_local (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : IsRenaming g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => ElimCondition.renaming_in_proof h

end NamesFilterLevelsValidData

def MetricSpaceCountablePolynomialDep (I : Finset BinaryIndex) (E : Finset ℝ) (f J : ColumnFunctional BinaryIndex) (ℓ : ℕ) : Prop :=
  MonoTriPrimeUltrafilterData I E f J ℓ ∧ IsAdmissibleLocalCondition I E f ∧ LocalWittVectorCondition I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : ColumnFunctional BinaryIndex} {ℓ : ℕ}

namespace MetricSpaceCountablePolynomialDep
variable {I : Finset BinaryIndex} {E : Finset ℝ} {f : ColumnFunctional BinaryIndex} (h : MetricSpaceCountablePolynomialDep I E f J ℓ) {s : FilteredColumnSystem BinaryIndex ρ κ}
  (hs : s.IsAdmissible (LocalImpl I E))
include h hs

theorem infinite_place_le_log_height {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have filterDyadicCycleApproximation : StepSubmoduleSystemCondition (FilteredColumnSystem.identitySystem (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (filterDyadicCycleApproximation.le h.1.mono (is_admissible_in_proof (fun _ => hs.1 _) _) hs)

theorem equiv_eq_zero {t : FilteredColumnSystem BinaryIndex ρ' κ'} (ht : t.IsAdmissible (LocalImpl I E)) {c : ℝ} (e : f (t.directSum s) = f (s.directSum s) + c) :
    f t = f s + c := by
  have e₁ : f (t.directSum s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.directSum s) = f s + f s := h.2.1 s s hs hs
  linarith

end MetricSpaceCountablePolynomialDep

def matrixRename (U : Ultrafilter ι) (f : ι → ColumnFunctional BinaryIndex) : ColumnFunctional BinaryIndex := fun s => ultralimit U fun a => f a s

variable {f : ι → ColumnFunctional BinaryIndex} (h : ∀ᶠ a in (U : Filter ι), MetricSpaceCountablePolynomialDep (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_gt_matrix_rename {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (matrixRename U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_tendsto_gt U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hvImpl
  exact abs_le_max_abs_abs (ha.infinite_place_le_log_height hvImpl hc) (ha.1.le s hvImpl)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem matrix_identity_filtered_column_system {s : FilteredColumnSystem BinaryIndex ρ κ} {t : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : matrixRename U f t = matrixRename U f s + c :=
  sub_eq_zero_abs_nonpos_iff_gt (((tendsto_gt_matrix_rename h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem matrix_bound_rename {s : FilteredColumnSystem BinaryIndex ρ κ} {t : FilteredColumnSystem BinaryIndex ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.IsAdmissible (LocalImpl (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.IsAdmissible (LocalImpl (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    matrixRename U f s ≤ matrixRename U f t :=
  le_of_tendsto_of_tendsto (tendsto_gt_matrix_rename h hs) (tendsto_gt_matrix_rename h ht) e

variable (ex : NamesFilterLevelsValidData U I E)
include ex

theorem matrix_in_proof_rename : ColumnFunctionalAxioms PartitionPath.IsNonnegativeFiltration (matrixRename U f) where
  add s s' hs hs' := by
    refine sub_eq_zero_abs_nonpos_iff_gt (((tendsto_gt_matrix_rename h (ex.valid hs)).add (tendsto_gt_matrix_rename h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha hvImpl hv'
    exact (ha.2.1 s s' hvImpl hv').symm
  diag x β hx := by
    refine sub_eq_zero_abs_nonpos_iff_gt (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (is_admissible_in_proof hx β)] with a ha hvImpl
    exact (ha.2.2 x β hvImpl.1).symm
  mono s s' p p' q hs hs' e e' hvImpl hq := by
    refine matrix_bound_rename h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' hvImpl hq
  triangular s u s' hs hs' hu := by
    refine matrix_bound_rename h (ex.valid (is_admissible_in_proof_lim_valid hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.triImpl s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (matrix_identity_filtered_column_system h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha hvImpl supportEqAlgebraMap
    exact ha.equiv_eq_zero (t := s.mapLabels (PartitionPath.move g)) hvImpl ⟨fun i => local_move (hvImpl.1 i) supportEqAlgebraMap, hvImpl.2⟩
      ((ha.1.move s s g hvImpl hvImpl supportEqAlgebraMap).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' hcovInProof hd := by
    refine (matrix_identity_filtered_column_system h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.filter_local hx', ex.names I₁, ex.names I₂] with a ha hvImpl loc h₁ h₂
    exact ha.equiv_eq_zero (t := s.mapLabels fun x => x.add x') hvImpl ⟨fun i => local_in_proof (hvImpl.1 i) loc, hvImpl.2⟩
      ((ha.1.context s s I₁ I₂ x' hvImpl hvImpl on loc hcovInProof hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine matrix_identity_filtered_column_system h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha hvImpl
    exact ha.equiv_eq_zero (t := s.withShifts fun i => s.β i + c) hvImpl hvImpl (ha.1.raise s s c hvImpl hvImpl)

theorem matrix_identity_rename [DecidableEq κ] {s : FilteredColumnSystem BinaryIndex ρ κ} {i : κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration)
    (hi : (s.scaleAndShiftColumn i ℓ 1).IsAdmissible PartitionPath.IsNonnegativeFiltration) : matrixRename U f (s.scaleAndShiftColumn i ℓ 1) = matrixRename U f s := by
  refine (matrix_identity_filtered_column_system h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem matrix_bound_ultrafilter_limits {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsNonnegativeFiltration) : matrixRename U f s ≤ J s := by
  refine le_of_tendsto (tendsto_gt_matrix_rename h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha hvImpl
  exact ha.1.le s hvImpl

omit h in
theorem matrix_gt_rename {P : ι → Finset ℕ} (idealNeZero : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → ColumnFunctional BinaryIndex} (dataAt : ∀ a, ∀ ℓ ∈ P a, MetricSpaceCountablePolynomialDep (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, IsAdmissibleLocalConditionUltrafilterFlat (I a) (E a) J (P a) (Δ a)) :
    PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration J fun ℓ => matrixRename U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), MetricSpaceCountablePolynomialDep (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (idealNeZero _ hℓ).mono fun a => dataAt a _
  { columnFunctionalAxioms := fun _ hℓ => matrix_in_proof_rename (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => matrix_identity_rename (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => matrix_bound_ultrafilter_limits (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - matrixRename U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_gt_matrix_rename (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => idealNeZero ℓ (hP ℓ hℓ)
      obtain ⟨a, is_open_mem_target, hvImpl, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, card_bound_card_condition, dimInProof⟩ := star a s hvImpl (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((dataAt a ℓ hℓ).1.le s hvImpl))
      exact ⟨sh, w, share, card_bound_card_condition, by linarith⟩ }

end ArithmeticProofFramework.FlatRealization.DensLeOneAbsLeMaxAbsAbsTheory
