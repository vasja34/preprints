module

public import UnaryHeights.Comparison.Gap
public import UnaryHeights.Realization.Balance
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
public import ArithmeticFoundation.GaussianModelRealization.PartitionPaths.DisjointEqMove
public import ArithmeticFoundation.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import ArithmeticFoundation.GaussianModelRealization.GaussianModels.SingleIdentityCondition

@[expose] public section

noncomputable section
namespace RankComparison
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.FiniteMassSubmoduleSystem
attribute [local instance] RealValuedLattice.metricSpaceInProof RealValuedLattice.complete_rank_metric

abbrev Label := {x : PartitionPath MixedAlphabetIndex // x.IsFinitelySupportedFiltration} × ℝ
abbrev Form (i : Type) [Fintype i] := SubmoduleEval ℚ Label i
variable {i : Type} [Fintype i]

def cuts (A : ArithmeticGaussianGeometry) (a : Label) : A.M.Sub Unit := (A.F a.1.1).step a.2
abbrev ev (A : ArithmeticGaussianGeometry) (e : Form i) := SubmoduleEval.eval (M := A.M.toSubmoduleSystem) (cuts A) e
def num (A : ArithmeticGaussianGeometry) (e : Form i) := rank (M := A.M) (ev A e)

theorem terms (A : ArithmeticGaussianGeometry) (U : A.M.Sub i) :
    A.IsStepGenerated U ↔ ∃ e : Form i, ev A e = U := by
  have h : Set.range (cuts A) = A.stepSubspaces := by
    ext S
    constructor
    · rintro ⟨⟨⟨x,h⟩,a⟩,rfl⟩
      exact ⟨x,a,h,rfl⟩
    · rintro ⟨x,a,h,rfl⟩
      exact ⟨⟨⟨x,h⟩,a⟩,rfl⟩
  rw [show A.IsStepGenerated U = SubmoduleSystem.GeneratedBy A.stepSubspaces i U from rfl, ← h]
  exact SubmoduleSystem.submodule_system_iff_submodule _ _

theorem dense (A : ArithmeticGaussianGeometry) (i : Type) [Fintype i] : DenseRange (ev A (i := i)) := by
  intro S
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨T,h,d⟩ := A.dense i S ε he
  exact ⟨T,(terms A T).mp h,d⟩

theorem move (g : renamingGroup MixedAlphabetIndex) (e : Form i) :
    ∃ u : Form i, ∀ A : ArithmeticGaussianGeometry, ev A u = (A.act.hom g).app i (ev A e) := by
  induction e with
  | gen a =>
    exact ⟨.gen (⟨a.1.val.move g.1,a.1.property.move g.2⟩,a.2),
      fun A => (A.act_step_eq_step_move g _ _ a.1.property).symm⟩
  | bot i => exact ⟨.bot i, fun A => (A.act.hom g).app_eq_bot.symm⟩
  | inf _ _ l r =>
    obtain ⟨x,h⟩ := l
    obtain ⟨y,k⟩ := r
    exact ⟨x.inf y, fun A => (congrArg₂ (· ⊓ ·) (h A) (k A)).trans
      ((A.act.hom g).app_identity _ _).symm⟩
  | sup _ _ l r =>
    obtain ⟨x,h⟩ := l
    obtain ⟨y,k⟩ := r
    exact ⟨x.sup y, fun A => (congrArg₂ (· ⊔ ·) (h A) (k A)).trans
      ((A.act.hom g).app_sup _ _).symm⟩
  | map t _ ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨x.map t, fun A => (congrArg (Sub.map t) (h A)).trans ((A.act.hom g).app_map _ _).symm⟩
  | comap t _ ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨x.comap t, fun A => (congrArg (Sub.comap t) (h A)).trans ((A.act.hom g).app_comap _ _).symm⟩

theorem unary_tensor (A : ArithmeticGaussianGeometry) (S T : A.M.Sub Unit) :
    rank (M := A.M) (S.rectProd T) = rank (M := A.M) (S ⊓ T) := by
  have eq : S.rectProd T = Sub.pi (fun _ : Unit => S ⊓ T) := by
    apply a_eq_b
    intro x
    rw [FlatRealization.KernelsElementsTheory.iff_and_congr_swap,submodule_system_iff]
    simp only [sub_matrix_eq,Submodule.mem_inf]
    exact ⟨fun h j => ⟨h.1 j,h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
  rw [eq,submodule_system_eq_sum]
  simp

theorem box (A : ArithmeticGaussianGeometry) (e : Form Unit) : 0 ≤ num A e ∧ num A e ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, (strict_mono_rank.monotone (le_top (a := ev A e))).trans A.mass.le⟩

theorem formulas (A B : ArithmeticGaussianGeometry) (e : Form Unit) :
    ∃ u : Form Unit, ∀ C : ArithmeticGaussianGeometry, C = A ∨ C = B →
      num C (e.inf u) = (num C e)^2 ∧ num C (e.sup u) = 2*num C e - (num C e)^2 := by
  obtain ⟨I,hA,hB⟩ := ((ArithmeticGaussianGeometry.at_top_submodule_system (A := A) ((terms A _).mpr ⟨e,rfl⟩)).and
    (ArithmeticGaussianGeometry.at_top_submodule_system (A := B) ((terms B _).mpr ⟨e,rfl⟩))).exists
  obtain ⟨J,g,d,_,m,n⟩ := KerMkEqBijectiveOfFiniteTheory.disjoint_eq_move I
  obtain ⟨u,hu⟩ := move g e
  refine ⟨u,fun C h => ?_⟩
  have hC : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration C.F I) Unit (ev C e) := by
    rcases h with rfl|rfl
    · exact hA
    · exact hB
  have hD : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration C.F J) Unit (ev C u) := by
    rw [hu]
    refine (C.act.hom g).matrix_ne_nat_abs (fun _ h => ?_) hC
    obtain ⟨x,a,hx,hi,rfl⟩ := h
    exact .gen ⟨_,a,hx.move g.2,hi.move m n,C.act_step_eq_step_move g x a hx⟩
  have z := C.prod I J d _ _ hC hD
  have t : rank (M := C.M) (ev C u) = num C e := by
    rw [hu,C.rank_act]
    rfl
  rw [unary_tensor,t] at z
  have j := rank_sup_add_rank_inf (M := C.M) (ev C e) (ev C u)
  rw [t,z] at j
  unfold num at *
  exact ⟨z.trans (pow_two _).symm, show rank (M := C.M) (ev C e ⊔ ev C u) = _ by linarith⟩

end RankComparison
