module

public import UnaryHeights.Rebuilding.Columns

@[expose] public section

noncomputable section
namespace CoveredGeometry
open ArithmeticProofFramework ArithmeticProofFramework.SubmoduleSystem ArithmeticProofFramework.SubmoduleSystem.Sub ArithmeticProofFramework.ClosedSubmoduleSystem
open MarkedSystem.LocalCore LocalExtensions LocalExtensions.Inside Filter Topology
open scoped ENNReal NNReal
set_option maxHeartbeats 1200000
namespace Copies
variable {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{0} R) (I : Type) {i k : Type}

variable [Nonempty I]
def inverse : Hom (linear M I) M.toSubmoduleSystem where
  app i _ :=
    { toFun := (equiv M I i).symm, map_inf' := (equiv M I i).symm.map_inf,
      map_sup' := (equiv M I i).symm.map_sup, map_bot' := (equiv M I i).symm.map_bot,
      map_top' := (equiv M I i).symm.map_top }
  app_map := by
    intro i k _ _ t X
    obtain ⟨x,rfl⟩ := (equiv M I i).surjective X
    change (equiv M I k).symm (((hom M I).app i x).map t) =
      ((equiv M I i).symm (equiv M I i x)).map t
    rw [← Hom.app_map,OrderIso.symm_apply_apply]
    exact (equiv M I k).symm_apply_apply _
  app_comap := by
    intro i k _ _ t X
    obtain ⟨x,rfl⟩ := (equiv M I k).surjective X
    change (equiv M I i).symm (((hom M I).app k x).comap t) =
      ((equiv M I k).symm (equiv M I k x)).comap t
    rw [← Hom.app_comap,OrderIso.symm_apply_apply]
    exact (equiv M I i).symm_apply_apply _

def metric : MeasuredSubmoduleSystem.{0} R where
  toSubmoduleSystem := linear M I
  rel X Y := M.rel ((inverse M I).app _ X) ((inverse M I).app _ Y)
  rel_eq_zero_of_le h := M.rel_eq_zero_of_le ((inverse M I).mono h)
  rel_inf X Y := by rw [Hom.app_identity,M.rel_inf]
  rel_add g h := M.rel_add ((inverse M I).mono g) ((inverse M I).mono h)
  rel_map t X Y := by rw [Hom.app_sup,Hom.app_map,Hom.app_comap,M.rel_map]

theorem back [Fintype i] (X : M.Sub i) :
    (inverse M I).app i ((hom M I).app i X) = X := (equiv M I i).symm_apply_apply _

def complete : CompleteMeasuredSubmoduleSystem.{0} R where
  toMeasuredSubmoduleSystem := metric M I
  strict := by
    intro i _ X Y h
    exact (equiv M I i).symm.le_iff_le.mp (M.strict h)
  complete := by
    constructor
    · intro i _ A m f
      obtain ⟨B,l,g⟩ := M.complete.up (fun n => (inverse M I).app i (A n))
        (fun _ _ e => (inverse M I).mono (m e)) f
      refine ⟨(hom M I).app i B,fun n => ?_,?_⟩
      · exact (congrArg (M.rel ((inverse M I).app i (A n))) (back M I B)).trans (l n)
      · exact g.congr (fun n => congrArg (fun D => M.rel D ((inverse M I).app i (A n))) (back M I B).symm)
    · intro i _ A m f
      obtain ⟨B,l,g⟩ := M.complete.down (fun n => (inverse M I).app i (A n))
        (fun _ _ e => (inverse M I).mono (m e)) f
      refine ⟨(hom M I).app i B,fun n => ?_,?_⟩
      · exact (congrArg (fun D => M.rel D ((inverse M I).app i (A n))) (back M I B)).trans (l n)
      · exact g.congr (fun n => congrArg (M.rel ((inverse M I).app i (A n))) (back M I B).symm)

theorem same [Fintype i] (X Y : M.Sub i) :
    (complete M I).rel ((hom M I).app i X) ((hom M I).app i Y) = M.rel X Y := by
  change M.rel ((inverse M I).app i _) ((inverse M I).app i _) = _
  rw [back,back]
end Copies

end CoveredGeometry
