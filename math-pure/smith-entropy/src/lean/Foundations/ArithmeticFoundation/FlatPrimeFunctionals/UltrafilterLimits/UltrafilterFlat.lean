-- Adapted for Absolute Shtuka. Descriptive names, imports and diagnostics.
module

public import ArithmeticFoundation.FlatPrimeFunctionals.PadicTensorValuations.InlInrIdentity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

instance : filterFlatEvaluations.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in filterFlatEvaluations, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def ultrafilterInProof : Ultrafilter (ℕ × ℕ) := Ultrafilter.of filterFlatEvaluations

structure FlatVleftIntegralUltrafilterData (F : Flat) (I : Finset BinaryIndex) (E : Finset ℝ) where
  Φ : ℕ × ℕ → GNonnegMonoGNonnegData (MoveCarrier E)
  singleIdentityUltrafilterFlat : ∀ p, 0 < p.1 → (Φ p).G = Flat.vleft (inlInrLocal E p.2 p.1)
  aevalIdentityIdentityUltrafilterFlat : ∀ p S, (Φ p).g S = F.g fun v : S => inlInrLocal E p.2 p.1 v
  le : ∀ p {X : MoveCarrier E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (labelledTensor T (inlInrLocal E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ), s.IsAdmissible (LocalImpl I E) →
    ∃ K : ℝ, ∀ᶠ p in filterFlatEvaluations, |cardSSup (Φ p) s I p.2 p.1| ≤ K

open Classical in
def FlatVleftIntegralUltrafilterData.q {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ} (Φ : FlatVleftIntegralUltrafilterData F I E) : ColumnFunctional BinaryIndex := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (ultrafilterInProof : Filter (ℕ × ℕ)) fun p => cardSSup (Φ.Φ p) s I p.2 p.1
  else 0

theorem FlatVleftIntegralUltrafilterData.tendsto_gt_ultrafilter {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ} (Φ : FlatVleftIntegralUltrafilterData F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) :
    Tendsto (fun p => cardSSup (Φ.Φ p) s I p.2 p.1) ultrafilterInProof (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (ultrafilterInProof : Filter (ℕ × ℕ)), cardSSup (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (ultrafilterInProof.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [FlatVleftIntegralUltrafilterData.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section b_gt
variable (I : Finset BinaryIndex) (E : Finset ℝ) (f : ColumnFunctional BinaryIndex)

def MatrixIsAdmissibleCondition : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.IsAdmissible (LocalImpl I E) → s'.IsAdmissible (LocalImpl I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def MatrixIsAdmissibleConditionUltrafilterFlat : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : FilteredColumnSystem BinaryIndex ρ' κ'), s.IsAdmissible (LocalImpl I E) →
  s'.IsAdmissible (LocalImpl I E) → (s.blockUpperTriangular u s').IsAdmissible (LocalImpl I E) → f (s.directSum s') ≤ f (s.blockUpperTriangular u s')

def IsAdmissibleLocalConditionUltrafilterFlatUltrafilterLimits (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : FilteredColumnSystem BinaryIndex ρ κ) (i : κ), s.IsAdmissible (LocalImpl I E) → (s.scaleAndShiftColumn i ℓ 1).IsAdmissible (LocalImpl I E) → f (s.scaleAndShiftColumn i ℓ 1) = f s

def EquivPermConditionUltrafilterFlat : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (g : Equiv.Perm (SampleSpace BinaryIndex)), s.IsAdmissible (LocalImpl I E) →
  s'.IsAdmissible (LocalImpl I E) → Renaming g I → f ((s.mapLabels (PartitionPath.move g)).directSum s') = f (s.directSum s')

def IsAdmissibleLocalConditionUltrafilterFlatDecidableEq' : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (I₁ I₂ : Finset BinaryIndex) (x' : PartitionPath BinaryIndex),
  s.IsAdmissible (LocalImpl I E) → s'.IsAdmissible (LocalImpl I E) → s.IsSupportedOn I₁ → LocalImpl I E x' → x'.IsFiltrationOn I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.mapLabels fun x => x.add x').directSum s') = f (s.directSum s')

def IsAdmissibleLocalConditionUltrafilterFlatDecidableEq : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ') (c : ℝ), s.IsAdmissible (LocalImpl I E) → s'.IsAdmissible (LocalImpl I E) →
  f ((s.withShifts fun i => s.β i + c).directSum s') = f (s.directSum s') + Fintype.card ρ * c

def IsAdmissibleLocalConditionUltrafilterLimits : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ'), s.IsAdmissible (LocalImpl I E) → s'.IsAdmissible (LocalImpl I E) →
  f (s.directSum s') ≤ f s + f s'

def IsAdmissibleLocalConditionDecidableEq : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ),
  s.IsAdmissible (LocalImpl I E) → f (s.directSum s) = 2 * f s

def IsAdmissibleLocalCondition : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : FilteredColumnSystem BinaryIndex ρ κ) (s' : FilteredColumnSystem BinaryIndex ρ' κ'), s.IsAdmissible (LocalImpl I E) → s'.IsAdmissible (LocalImpl I E) →
  f (s.directSum s') = f s + f s'

def LocalWittVectorCondition : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → PartitionPath BinaryIndex) (β : ρ → ℝ),
  (∀ j, LocalImpl I E (x j)) → f (FilteredColumnSystem.identitySystem x β) = ∑ j, β j

def IsAdmissibleLocalConditionColumnFunctional (J : ColumnFunctional BinaryIndex) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ),
  s.IsAdmissible (LocalImpl I E) → f s ≤ J s

def IsAdmissibleLocalConditionUltrafilterFlat (J : ColumnFunctional BinaryIndex) (P : Finset ℕ) (Δ : ℕ → ColumnFunctional BinaryIndex) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem BinaryIndex ρ κ), s.IsAdmissible (LocalImpl I E) →
    ∀ ε > 0, ∃ sh w, IsShiftSubgradient J s sh ∧ IsRowAllocation s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ logWeightPlusEntropy s.v w + ε

structure MonoTriPrimeUltrafilterData (J : ColumnFunctional BinaryIndex) (ℓ : ℕ) : Prop where
  mono : MatrixIsAdmissibleCondition I E f
  triImpl : MatrixIsAdmissibleConditionUltrafilterFlat I E f
  prime : IsAdmissibleLocalConditionUltrafilterFlatUltrafilterLimits I E f ℓ
  move : EquivPermConditionUltrafilterFlat I E f
  context : IsAdmissibleLocalConditionUltrafilterFlatDecidableEq' I E f
  raise : IsAdmissibleLocalConditionUltrafilterFlatDecidableEq I E f
  le : IsAdmissibleLocalConditionColumnFunctional I E f J
end b_gt

end ArithmeticProofFramework.FlatRealization
