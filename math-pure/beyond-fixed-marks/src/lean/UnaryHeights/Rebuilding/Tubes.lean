module

public import UnaryHeights.Rebuilding.Balance
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SMembership

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Base
variable (b : Base) {i k m : Type} [Fintype i] [Fintype k] [Fintype m]

variable {S R : b.T.Sub i}

theorem tubes (s : S ∈ b.T.C i) (r : R ∈ b.T.C i) :
    b.T.rel S R = ⨆ n : ℕ, b.T.rel (b.T.subInProof n S) (b.T.subInProof n R) := by
  rw [b.T.rel_eq_iSup_rel_sup_scale S s R r]
  apply iSup_congr
  intro n
  unfold subInProof
  rw [← b.T.toMeasuredSubmoduleSystem.rel_identity (S ⊔ _),sup_sup_distrib_right S R]

theorem closed (A : ℕ → b.T.Sub i) (X : b.T.Sub i) (h : ∀ n, A n ∈ b.T.C i)
    (lim : Tendsto (fun n => b.T.rel (A n) X + b.T.rel X (A n)) atTop (𝓝 0)) : X ∈ b.T.C i := by
  have lat (j : ℕ) : b.T.subInProof j X ∈ b.T.L i := by
    apply b.T.closed (fun n => b.T.subInProof j (A n)) _ (fun n => b.T.sup_scale_mem_L j _ (h n))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le)
      fun _ => add_le_add (b.T.toMeasuredSubmoduleSystem.rel_le_enn_real _ _ _) (b.T.toMeasuredSubmoduleSystem.rel_le_enn_real _ _ _)
  obtain ⟨Y,y,e⟩ := b.T.limit _ lat (fun n => (StrictSupLeSupRightTheory.add_identity_s_membership n X).symm)
  change ∀ j : ℕ, b.T.subInProof j Y = b.T.subInProof j X at e
  have ax (n) : b.T.rel (A n) Y ≤ b.T.rel (A n) X := by
    rw [b.tubes (h n) y]
    exact iSup_le fun j => by rw [e j]; exact b.T.toMeasuredSubmoduleSystem.rel_le_enn_real _ _ _
  have xa (n) : b.T.rel Y (A n) ≤ b.T.rel X (A n) := by
    rw [b.tubes y (h n)]
    exact iSup_le fun j => by rw [e j]; exact b.T.toMeasuredSubmoduleSystem.rel_le_enn_real _ _ _
  have l : Tendsto (fun n => b.T.rel (A n) Y + b.T.rel Y (A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => zero_le) (fun n => add_le_add (ax n) (xa n))
  open scoped ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory in
    have v : Y = X := tendsto_nhds_unique (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr l) (EMetricSpaceEqOfEdistEqZeroTheory.filter_iff.mpr lim)
    exact v ▸ y

theorem closed_up (A : ℕ → b.T.Sub i) (a : ∀ n, A n ∈ b.T.C i) (m : Monotone A)
    (f : (⨆ n, b.T.rel (A n) (A 0)) ≠ ∞) :
    ∃ Y ∈ b.T.C i, (∀ n, A n ≤ Y) ∧ Tendsto (fun n => b.T.rel Y (A n)) atTop (𝓝 0) := by
  obtain ⟨Y,e,t⟩ := b.T.complete.up A m f
  exact ⟨Y,b.closed A Y a (by simpa only [e,zero_add] using t),fun n => b.T.strict (e n),t⟩

theorem closed_down (A : ℕ → b.T.Sub i) (a : ∀ n, A n ∈ b.T.C i) (m : Antitone A)
    (f : (⨆ n, b.T.rel (A 0) (A n)) ≠ ∞) :
    ∃ Y ∈ b.T.C i, (∀ n, Y ≤ A n) ∧ Tendsto (fun n => b.T.rel (A n) Y) atTop (𝓝 0) := by
  obtain ⟨Y,e,t⟩ := b.T.complete.down A m f
  exact ⟨Y,b.closed A Y a (by simpa only [e,add_zero] using t),fun n => b.T.strict (e n),t⟩

end Base

end CoveredGeometry
